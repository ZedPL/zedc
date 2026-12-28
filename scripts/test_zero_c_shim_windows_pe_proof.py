#!/usr/bin/env python3
"""Windows x64 & ARM64 PE32+ Empty-Stub Format & Linux-Mock KERNEL32 Bridge Check.

Honest scope note (P73):
- The 4096-byte `x86_64` (`0x8664`) and `ARM64` (`0xAA64`) PE32+ images built by
  `rt_exp_win_pe_image.zed` are EMPTY STUB PROGRAMS containing only a fixed `ExitProcess(0)`
  start routine and 12 uncalled `KERNEL32.dll` IAT jump thunks; they contain NONE of the
  compiled Zed runtime functions.
- `rt_exp_win_kernel32.zed` is compiled by the host compiler into a Linux SysV ELF object
  and exercised on Linux against Linux-ABI C mocks of `KERNEL32.dll` — NOT run on Windows
  or under Wine, and NOT linked into the PE32+ images.
- Claiming CRT-free Windows execution requires Win64/ARM64-Windows ABI codegen, linking
  the compiled runtime into a PE32+ image, and running it on Windows (`windows-latest`) or Wine.

Gates verified by this script:
1. Style (`<=500L`, `<=110C`, `<=80L`/fn, `PortCaps = []`), non-circularity, `fmt --check`, `check`.
2. `rt_exp_win_kernel32.o` (Linux host ELF) exports all 40 unified-header `s1_*`/`zed_s1_alloc`
   symbols and every external undefined symbol (`nm -u` minus object-defined symbols) is strictly
   in the exact allowlist of 12 `KERNEL32.dll` APIs + 10 low-level `__rt_*` helpers + 13
   non-allocating compiler int/const helpers, failing on any other symbol (P74).
3. Materializes both 4096B empty-stub PE32+ executables (`x86_64` and `ARM64`) from pure Zed.
4. Independently audits DOS/PE/COFF/PE32+ headers, `ExitProcess(0)` stub entrypoint, CheckSum,
   `.pdata`, `.reloc`, and `KERNEL32.dll`-only imports (plus `llvm-readobj` when installed).
5. Verifies fail-closed PE32+ & P74 symbol-allowlist negative controls (injected `msvcrt.dll`,
   bad checksum, bad entry, and unallowlisted `rt_shim.c` undefined symbols rejected by name).
6. Runs `rt_exp_win_rtg_tests.zed` on Linux against Linux-ABI `KERNEL32.dll` mocks (`0` leaks).
7. Q396 in-place replacement gate: links `rt_exp_win_kernel32.o` directly in place of the C
   runtime's allocator/RC symbols (ZERO `rt_shim.c`), runs `s1_win_utf8_to_utf16le_buf` on
   2,000,000 chars twice (`0` live objects, `0` leaks), tests recursive multi-kind child release
   and >352-child worklist spill, and proves unknown-header `s1_rc_drop` aborts (`rc=134`).
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

REQUIRED_K32_EXPORTS: tuple[str, ...] = (
    "s1_heap_alloc",
    "s1_box_alloc",
    "s1_box_alloc_big",
    "zed_s1_alloc",
    "s1_box_pair",
    "s1_box_pair_rc",
    "s1_box_pair_taglist",
    "s1_box_clone",
    "s1_box_set",
    "s1_box_take_field",
    "s1_heap_alloc_bytes",
    "s1_heap_live_objects",
    "s1_rc_live_objects",
    "s1_rc_dup",
    "s1_rc_inc",
    "s1_rc_drop",
    "s1_rc_dup_tagged",
    "s1_rc_drop_tagged",
    "s1_rc_dup_taglist",
    "s1_rc_drop_taglist",
    "s1_verify_live_zero",
    "s1_win_utf8_to_utf16le_buf",
    "s1_win_create_file_w",
    "s1_win_read_file",
    "s1_win_write_file",
    "s1_win_close_handle",
    "s1_stdout_write",
    "s1_stderr_write",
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
    "s1_tty_restore_all",
    "s1_win_exit_process",
)

REQUIRED_KERNEL32_IMPORTS: tuple[str, ...] = (
    "VirtualAlloc",
    "VirtualFree",
    "GetStdHandle",
    "CreateFileW",
    "ReadFile",
    "WriteFile",
    "CloseHandle",
    "GetConsoleMode",
    "SetConsoleMode",
    "GetConsoleScreenBufferInfo",
    "GetEnvironmentVariableW",
    "ExitProcess",
)

# Exact low-level MMIO/state/atomic helpers supplied by the host/lowering harness (P74).
ALLOWED_RT_LOWLEVEL_HELPERS: frozenset[str] = frozenset(
    {
        "__rt_atomic_add_u64",
        "__rt_load_u8",
        "__rt_load_u16",
        "__rt_load_u32",
        "__rt_load_u64",
        "__rt_state_base",
        "__rt_store_u8",
        "__rt_store_u16",
        "__rt_store_u32",
        "__rt_store_u64",
    }
)

# Exact non-allocating compiler-emitted int/const/empty-array helpers required by stage2-compiled
# rt_exp_win_kernel32.o (supplied directly by Q396_INPLACE_HARNESS_C, P74).
ALLOWED_COMPILER_INT_CONST_HELPERS: frozenset[str] = frozenset(
    {
        "g_s1_bigint_active",
        "s1_arr_empty",
        "s1_const_cache_get",
        "s1_const_cache_put",
        "s1_int_add_slow",
        "s1_int_bitand",
        "s1_int_bitor",
        "s1_int_cmp_slow",
        "s1_int_drop",
        "s1_int_dup",
        "s1_int_shl",
        "s1_int_shr",
        "s1_int_sub_slow",
    }
)

ALLOWED_K32_EXTERNAL_UNDEFS: frozenset[str] = (
    frozenset(REQUIRED_KERNEL32_IMPORTS)
    | ALLOWED_RT_LOWLEVEL_HELPERS
    | ALLOWED_COMPILER_INT_CONST_HELPERS
)

FORBIDDEN_SYMBOL_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "msvcrt",
    "ucrtbase",
    "vcruntime",
    "libc",
    "glibc",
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
        "getenv",
        "_isatty",
        "isatty",
        "atexit",
        "exit",
        "abort",
    }
)

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{(?![^{}]*\belse\s+#)[^{}]*->")),
)

MOCK_KERNEL32_HARNESS_C = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

static uint8_t g_state[4096];
static int64_t g_is_tty = 1;
static uint32_t g_console_mode = 7;
static int64_t g_env_mode = 0;
static int64_t g_valloc_live = 0;
static int64_t g_last_stdout_len = 0;
static uint8_t g_file_buf[4096];
static uint32_t g_file_len = 0;
static uint32_t g_file_pos = 0;
static int g_file_open = 0;
static const uint8_t g_tty_in[2] = { 'Z', 'E' };
static int g_tty_in_pos = 0;

int64_t __rt_state_base(void) { return (int64_t)(uintptr_t)g_state; }
int64_t __rt_load_u64(int64_t addr) { int64_t v = 0; memcpy(&v, (const void *)(uintptr_t)addr, 8); return v; }
int64_t __rt_store_u64(int64_t addr, int64_t val) { memcpy((void *)(uintptr_t)addr, &val, 8); return 0; }
int64_t __rt_load_u32(int64_t addr) { uint32_t v = 0; memcpy(&v, (const void *)(uintptr_t)addr, 4); return (int64_t)v; }
int64_t __rt_store_u32(int64_t addr, int64_t val) { uint32_t v = (uint32_t)val; memcpy((void *)(uintptr_t)addr, &v, 4); return 0; }
int64_t __rt_load_u16(int64_t addr) { uint16_t v = 0; memcpy(&v, (const void *)(uintptr_t)addr, 2); return (int64_t)v; }
int64_t __rt_store_u16(int64_t addr, int64_t val) { uint16_t v = (uint16_t)val; memcpy((void *)(uintptr_t)addr, &v, 2); return 0; }
int64_t __rt_load_u8(int64_t addr) { return (int64_t)(*(const uint8_t *)(uintptr_t)addr); }
int64_t __rt_store_u8(int64_t addr, int64_t val) { *(uint8_t *)(uintptr_t)addr = (uint8_t)val; return 0; }
int64_t __rt_atomic_add_u64(int64_t addr, int64_t delta) {
    int64_t *p = (int64_t *)(uintptr_t)addr;
    return __atomic_fetch_add(p, delta, __ATOMIC_SEQ_CST);
}

int64_t __win_mock_reset(int64_t is_tty, int64_t init_mode, int64_t env_mode) {
    g_is_tty = is_tty;
    g_console_mode = (uint32_t)init_mode;
    g_env_mode = env_mode;
    g_last_stdout_len = 0;
    g_tty_in_pos = 0;
    g_file_len = 0;
    g_file_pos = 0;
    g_file_open = 0;
    uint64_t zero = 0;
    memcpy(g_state + 40, &zero, 8);
    memcpy(g_state + 48, &zero, 8);
    return 0;
}
int64_t __win_mock_console_mode(void) { return (int64_t)g_console_mode; }
int64_t __win_mock_valloc_live(void) { return g_valloc_live; }
int64_t __win_mock_last_stdout_len(void) { return g_last_stdout_len; }

int64_t VirtualAlloc(int64_t addr, int64_t size, int64_t alloc_type, int64_t prot) {
    (void)addr;
    if (size <= 0 || alloc_type != 0x3000 || prot != 0x04) return 0;
    void *p = calloc(1, (size_t)size);
    if (p) g_valloc_live++;
    return (int64_t)(uintptr_t)p;
}

int64_t VirtualFree(int64_t addr, int64_t size, int64_t free_type) {
    (void)size;
    if (addr == 0 || free_type != 0x8000) return 0;
    free((void *)(uintptr_t)addr);
    g_valloc_live--;
    return 1;
}

int64_t GetStdHandle(int64_t std_handle) {
    if (std_handle == -10) return 100;
    if (std_handle == -11) return 101;
    if (std_handle == -12) return 102;
    return -1;
}

int64_t CreateFileW(int64_t path_w, int64_t access, int64_t share, int64_t sec, int64_t disp, int64_t flags, int64_t tmpl) {
    (void)access; (void)share; (void)sec; (void)disp; (void)flags; (void)tmpl;
    if (path_w == 0) return -1;
    const uint16_t *w = (const uint16_t *)(uintptr_t)path_w;
    if (w[0] == 0) return -1;
    g_file_open = 1;
    g_file_len = 0;
    g_file_pos = 0;
    return 200;
}

int64_t WriteFile(int64_t h, int64_t buf, int64_t nbytes, int64_t nwritten_ptr, int64_t ovl) {
    (void)ovl;
    if (buf == 0 || nwritten_ptr == 0 || nbytes < 0) return 0;
    uint32_t nw = (uint32_t)nbytes;
    if (h == 101) {
        g_last_stdout_len = nbytes;
        memcpy((void *)(uintptr_t)nwritten_ptr, &nw, 4);
        return 1;
    }
    if (h == 102) {
        memcpy((void *)(uintptr_t)nwritten_ptr, &nw, 4);
        return 1;
    }
    if (h == 200 && g_file_open) {
        if (g_file_len + nw > sizeof(g_file_buf)) nw = (uint32_t)(sizeof(g_file_buf) - g_file_len);
        memcpy(g_file_buf + g_file_len, (const void *)(uintptr_t)buf, nw);
        g_file_len += nw;
        memcpy((void *)(uintptr_t)nwritten_ptr, &nw, 4);
        return 1;
    }
    return 0;
}

int64_t ReadFile(int64_t h, int64_t buf, int64_t nbytes, int64_t nread_ptr, int64_t ovl) {
    (void)ovl;
    if (buf == 0 || nread_ptr == 0 || nbytes <= 0) return 0;
    if (h == 100) {
        if (g_tty_in_pos >= 2) {
            uint32_t z = 0;
            memcpy((void *)(uintptr_t)nread_ptr, &z, 4);
            return 1;
        }
        *(uint8_t *)(uintptr_t)buf = g_tty_in[g_tty_in_pos++];
        uint32_t one = 1;
        memcpy((void *)(uintptr_t)nread_ptr, &one, 4);
        return 1;
    }
    if (h == 200 && g_file_open) {
        uint32_t avail = g_file_len > g_file_pos ? g_file_len - g_file_pos : 0;
        uint32_t nr = (uint32_t)nbytes < avail ? (uint32_t)nbytes : avail;
        if (nr > 0) memcpy((void *)(uintptr_t)buf, g_file_buf + g_file_pos, nr);
        g_file_pos += nr;
        memcpy((void *)(uintptr_t)nread_ptr, &nr, 4);
        return 1;
    }
    return 0;
}

int64_t CloseHandle(int64_t h) {
    if (h == 200 && g_file_open) { g_file_open = 0; return 1; }
    return 0;
}

int64_t GetConsoleMode(int64_t h, int64_t mode_ptr) {
    if (!g_is_tty || mode_ptr == 0 || (h != 100 && h != 102)) return 0;
    memcpy((void *)(uintptr_t)mode_ptr, &g_console_mode, 4);
    return 1;
}

int64_t SetConsoleMode(int64_t h, int64_t mode) {
    if (!g_is_tty || h != 100) return 0;
    g_console_mode = (uint32_t)mode;
    return 1;
}

int64_t GetConsoleScreenBufferInfo(int64_t h, int64_t info_ptr) {
    if (!g_is_tty || info_ptr == 0 || (h != 101 && h != 102)) return 0;
    uint8_t *p = (uint8_t *)(uintptr_t)info_ptr;
    memset(p, 0, 22);
    int16_t left = 0, top = 0, right = 119, bottom = 39;
    memcpy(p + 10, &left, 2);
    memcpy(p + 12, &top, 2);
    memcpy(p + 14, &right, 2);
    memcpy(p + 16, &bottom, 2);
    return 1;
}

int64_t GetEnvironmentVariableW(int64_t name_w, int64_t buf_w, int64_t cap_w) {
    if (name_w == 0 || buf_w == 0 || cap_w < 8) return 0;
    const uint16_t *nm = (const uint16_t *)(uintptr_t)name_w;
    uint16_t *out = (uint16_t *)(uintptr_t)buf_w;
    if (nm[0] == 'N' && nm[1] == 'O' && g_env_mode == 1) {
        out[0] = '1'; out[1] = 0; return 1;
    }
    if (nm[0] == 'T' && nm[1] == 'E' && g_env_mode == 2) {
        out[0] = 'd'; out[1] = 'u'; out[2] = 'm'; out[3] = 'b'; out[4] = 0; return 4;
    }
    return 0;
}

int64_t ExitProcess(int64_t code) { exit((int)code); return 0; }
"""

Q396_INPLACE_HARNESS_C = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

/* Minimal non-allocating integer/const stubs so rt_exp_win_kernel32.o links with ZERO rt_shim.c. */
int64_t g_s1_bigint_active = 0;
int64_t s1_int_dup(int64_t v) { return v; }
void s1_int_drop(int64_t v) { (void)v; }
int64_t s1_int_add_slow(int64_t a, int64_t b) { return a + b; }
int64_t s1_int_sub_slow(int64_t a, int64_t b) { return a - b; }
int64_t s1_int_cmp_slow(int64_t a, int64_t b) { return (a > b) - (a < b); }
int64_t s1_int_bitand(int64_t a, int64_t b) { return a & b; }
int64_t s1_int_bitor(int64_t a, int64_t b) { return a | b; }
int64_t s1_int_shl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a << (b & 63)); }
int64_t s1_int_shr(int64_t a, int64_t b) { return (int64_t)((uint64_t)a >> (b & 63)); }
int64_t s1_arr_empty(void) { return 0; }
int64_t s1_const_cache_get(int64_t s) { (void)s; return 0; }
int64_t s1_const_cache_put(int64_t s, int64_t v) { (void)s; return v; }

extern int64_t __win_mock_valloc_live(void);
extern int64_t s1_heap_alloc(int64_t nbytes);
extern int64_t s1_box_alloc(int64_t nwords, int64_t ptr_mask48);
extern int64_t s1_box_alloc_big(int64_t nwords, int64_t rodata_bm_ptr);
extern int64_t s1_box_pair_rc(int64_t a, int64_t b, int64_t rc_enc);
extern int64_t s1_box_clone(int64_t src_ptr, int64_t nwords);
extern int64_t s1_box_set(int64_t src_ptr, int64_t nwords, int64_t fpos, int64_t val_w);
extern int64_t s1_box_take_field(int64_t box_ptr, int64_t fpos);
extern int64_t s1_rc_dup(int64_t p);
extern int64_t s1_rc_drop(int64_t p);
extern int64_t s1_heap_live_objects(void);
extern int64_t s1_verify_live_zero(void);
extern int64_t s1_win_utf8_to_utf16le_buf(int64_t src, int64_t len, int64_t dst, int64_t cap);

static long read_rss_kib(void) {
    FILE *f = fopen("/proc/self/status", "r");
    if (!f) return 0;
    char line[256];
    long rss = 0;
    while (fgets(line, sizeof(line), f)) {
        if (strncmp(line, "VmRSS:", 6) == 0) {
            rss = strtol(line + 6, NULL, 10);
            break;
        }
    }
    fclose(f);
    return rss;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--bad-header") == 0) {
        /* Foreign allocator block lacking WIN_HDR_MAGIC -> MUST stop with exit code 134. */
        uint64_t *raw = (uint64_t *)calloc(8, sizeof(uint64_t));
        raw[1] = 0xDEADBEEFCAFEBABEULL; /* wrong magic */
        raw[2] = 1ULL;                  /* rc = 1 */
        raw[3] = 5ULL;                  /* meta = BOX */
        int64_t p = (int64_t)(uintptr_t)(raw + 4);
        int64_t rc = s1_rc_drop(p);
        fprintf(stderr, "ERROR: s1_rc_drop returned %lld on unknown header instead of stopping!\n", (long long)rc);
        return 1;
    }

    /* 1. Exact Q396 2,000,000-char UTF-8 -> UTF-16LE stress run (twice) proving 0 leaks & ~0 KiB RSS delta. */
    const int64_t N = 2000000;
    char *src = (char *)malloc((size_t)N);
    uint16_t *dst = (uint16_t *)malloc((size_t)(N + 2) * sizeof(uint16_t));
    if (!src || !dst) return 2;
    memset(src, 'A', (size_t)N);

    int64_t n1 = s1_win_utf8_to_utf16le_buf((int64_t)(uintptr_t)src, N, (int64_t)(uintptr_t)dst, N + 2);
    long rss1 = read_rss_kib();
    int64_t n2 = s1_win_utf8_to_utf16le_buf((int64_t)(uintptr_t)src, N, (int64_t)(uintptr_t)dst, N + 2);
    long rss2 = read_rss_kib();
    free(src);
    free(dst);
    if (n1 != N || n2 != N) { fprintf(stderr, "utf16 len mismatch %lld %lld\n", (long long)n1, (long long)n2); return 3; }
    if (s1_heap_live_objects() != 0 || s1_verify_live_zero() != 1 || __win_mock_valloc_live() != 0) {
        fprintf(stderr, "Q396 leak after 2M chars: live=%lld valloc=%lld\n",
                (long long)s1_heap_live_objects(), (long long)__win_mock_valloc_live());
        return 4;
    }
    if (rss2 - rss1 > 4096) {
        fprintf(stderr, "Q396 RSS grew by %ld KiB across repeated 2M runs\n", rss2 - rss1);
        return 5;
    }

    /* 2. Recursive multi-kind child release (BOX -> PAIR -> BOX_BIG -> STR leaves) + CoW set/clone/take. */
    int64_t c0 = s1_heap_alloc(16);
    int64_t c1 = s1_heap_alloc(16);
    int64_t c2 = s1_heap_alloc(16);
    int64_t pr = s1_box_pair_rc(c1, c2, 3);
    int64_t bx = s1_box_alloc(3, 3);
    ((int64_t *)(uintptr_t)bx)[0] = c0;
    ((int64_t *)(uintptr_t)bx)[1] = pr;
    ((int64_t *)(uintptr_t)bx)[2] = 99;
    int64_t cl = s1_box_clone(bx, 3);
    int64_t c3 = s1_heap_alloc(16);
    int64_t cl2 = s1_box_set(cl, 3, 0, c3);
    int64_t taken = s1_box_take_field(cl2, 0);
    if (cl2 != cl || taken != c3) return 6;
    s1_rc_drop(taken);
    s1_rc_drop(cl2);
    int64_t f_tree = s1_rc_drop(bx);
    if (f_tree != 5 || s1_heap_live_objects() != 0 || __win_mock_valloc_live() != 0) {
        fprintf(stderr, "Q396 tree release mismatch f=%lld live=%lld valloc=%lld\n",
                (long long)f_tree, (long long)s1_heap_live_objects(), (long long)__win_mock_valloc_live());
        return 7;
    }

    /* 3. Worklist spill (>352 children): 400-word BOX_BIG holding 400 RC leaves. */
    uint64_t bm[7];
    memset(bm, 0xFF, sizeof(bm));
    int64_t big = s1_box_alloc_big(400, (int64_t)(uintptr_t)bm);
    for (int i = 0; i < 400; ++i) {
        ((int64_t *)(uintptr_t)big)[i] = s1_heap_alloc(16);
    }
    int64_t f_big = s1_rc_drop(big);
    if (f_big != 401 || s1_heap_live_objects() != 0 || __win_mock_valloc_live() != 0) {
        fprintf(stderr, "Q396 spill release mismatch f=%lld live=%lld valloc=%lld\n",
                (long long)f_big, (long long)s1_heap_live_objects(), (long long)__win_mock_valloc_live());
        return 8;
    }

    printf("Q396_INPLACE_OK: 2M_x2_rss_delta=%ldKiB live=0 valloc=0 tree_freed=5 spill400_freed=401\n",
           rss2 - rss1);
    return 0;
}
"""


def run_cmd(
    argv: list[str], cwd: Path, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(argv, cwd=cwd, env=env, text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={proc.returncode}): {' '.join(argv)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def audit_style_and_check(repo_root: Path, compiler: Path) -> None:
    win_dir = repo_root / "zed/prelude/rt_exports_win"
    zed_files = sorted(win_dir.glob("*.zed"))
    if len(zed_files) < 3:
        raise RuntimeError(f"expected >= 3 .zed files in {win_dir}, found {zed_files}")
    for zf in zed_files:
        text = zf.read_text(encoding="utf-8")
        lines = text.splitlines()
        if len(lines) > 500:
            raise RuntimeError(f"{zf}: {len(lines)} lines exceeds 500-line cap")
        for ln, line in enumerate(lines, 1):
            if len(line) > 110:
                raise RuntimeError(f"{zf}:{ln}: {len(line)} cols exceeds 110-col cap")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{zf}: missing `PortCaps = [];`")
        if zf.name in ("rt_exp_win_kernel32.zed", "rt_exp_win_rc_helpers.zed"):
            code_only = "\n".join(
                ln for ln in lines if not ln.lstrip().startswith("//")
            )
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if pat.search(code_only):
                    raise RuntimeError(f"{zf}: forbidden circular pattern `{label}`")
        run_cmd([str(compiler), "fmt", "--check", str(zf)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(zf)], cwd=repo_root)
    print(f"[1/7] Style, non-circularity, fmt --check & check PASS ({len(zed_files)} files)")


def validate_k32_object_symbols(
    defs: set[str], undefs: set[str], obj_label: str
) -> tuple[list[str], list[str]]:
    """Validates exports and enforces the exact P74 undefined-symbol allowlist."""
    missing_exp = [s for s in REQUIRED_K32_EXPORTS if s not in defs]
    if missing_exp:
        raise RuntimeError(f"missing @export_c exports in {obj_label}: {missing_exp}")

    # Symbols defined in the same object (e.g., self-referenced @export_c wrappers) are resolved
    # internally; audit every truly external undefined symbol strictly against the exact allowlist.
    external_undefs = undefs - defs
    missing_k32 = [s for s in REQUIRED_KERNEL32_IMPORTS if s not in external_undefs]
    if missing_k32:
        raise RuntimeError(f"missing KERNEL32.dll imports in {obj_label}: {missing_k32}")

    unexpected_undefs = sorted(external_undefs - ALLOWED_K32_EXTERNAL_UNDEFS)
    if unexpected_undefs:
        raise RuntimeError(
            f"unexpected undefined external symbol(s) in {obj_label} "
            f"(not in the 12 KERNEL32.dll imports or explicit helper allowlists): {unexpected_undefs}"
        )

    for sym in sorted(defs | undefs):
        low = sym.lower()
        for bad in FORBIDDEN_SYMBOL_SUBSTRS:
            if bad in low:
                raise RuntimeError(f"forbidden symbol `{sym}` matched `{bad}` in {obj_label}")
        if sym in FORBIDDEN_EXACT_SYMS:
            raise RuntimeError(f"forbidden CRT/libc symbol `{sym}` in {obj_label}")

    used_lowlevel = sorted(external_undefs & ALLOWED_RT_LOWLEVEL_HELPERS)
    used_compiler = sorted(external_undefs & ALLOWED_COMPILER_INT_CONST_HELPERS)
    return used_lowlevel, used_compiler


def audit_k32_object_symbols(repo_root: Path, compiler: Path, obj_path: Path) -> None:
    k32_zed = repo_root / "zed/prelude/rt_exports_win/rt_exp_win_kernel32.zed"
    run_cmd([str(compiler), "emit-obj", str(k32_zed), str(obj_path)], cwd=repo_root)

    defs_out = run_cmd(["nm", "--defined-only", "-g", str(obj_path)], cwd=repo_root).stdout
    defs = {line.split()[-1] for line in defs_out.splitlines() if line.strip()}
    undefs_out = run_cmd(["nm", "-u", str(obj_path)], cwd=repo_root).stdout
    undefs = {line.split()[-1] for line in undefs_out.splitlines() if line.strip()}

    used_lowlevel, used_compiler = validate_k32_object_symbols(defs, undefs, str(obj_path))

    print(
        f"[2/7] Linux-ELF object symbol audit PASS: {len(REQUIRED_K32_EXPORTS)} unified s1_*/zed_s1_alloc "
        f"exports, {len(REQUIRED_KERNEL32_IMPORTS)} KERNEL32.dll imports, "
        f"{len(used_lowlevel)} low-level __rt_* helpers, "
        f"{len(used_compiler)} compiler int/const helpers, 0 unexpected undefs "
        f"(Linux SysV ELF; not Win64 PE)"
    )


def emit_pe_from_pure_zed(
    repo_root: Path,
    compiler: Path,
    pure_rt: tuple[Path, Path],
    machine_const: str,
    work_dir: Path,
    out_exe: Path,
) -> bytes:
    scripts_dir = str(repo_root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    work_dir.mkdir(parents=True, exist_ok=True)
    pe_src = (repo_root / "zed/prelude/rt_exports_win/rt_exp_win_pe_image.zed").read_text(encoding="utf-8")
    runner_zed = work_dir / f"emit_{machine_const.lower()}.zed"
    runner_bin = work_dir / f"emit_{machine_const.lower()}"
    runner_zed.write_text(
        pe_src
        + '\nlocal dump_pe_hex(bs: [int]) -> int {\n'
        + '    hex = "0123456789abcdef";\n'
        + '    _w = loop i {\n'
        + '        initial .k = 0;\n'
        + '        while i < bs.len;\n'
        + '        b = bitAnd(gb(bs, i), 255);\n'
        + '        _o = writeStdout(hex.slice(shr(b, 4), shr(b, 4) + 1) ++ hex.slice(bitAnd(b, 15), bitAnd(b, 15) + 1));\n'
        + '        k\' = k + 1;\n'
        + '    }.k;\n'
        + '    _nl = writeStdout("\\n");\n'
        + '    0\n'
        + '}\n\n'
        + "main() -> int {\n"
        + f"    bs = emit_win_pe32plus_exe({machine_const});\n"
        + "    _d = dump_pe_hex(bs);\n"
        + f"    verify_pe32plus_crt_free(bs, {machine_const})\n"
        + "}\n",
        encoding="utf-8",
    )
    rt_archive, start_obj = pure_rt
    rt_helper.emit_and_link_zed_pure(
        repo_root, compiler, runner_zed, runner_bin, work_dir, rt_archive, start_obj
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    proc = run_cmd([str(runner_bin)], cwd=repo_root, env=strict_env)
    hex_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if not hex_lines:
        raise RuntimeError(f"empty PE hex output for {machine_const}")
    raw = bytes.fromhex(hex_lines[-1])
    out_exe.write_bytes(raw)
    if len(raw) != 4096:
        raise RuntimeError(f"expected 4096 PE bytes from {machine_const}, got {len(raw)}")
    return raw


def compute_pe_checksum(data: bytes) -> int:
    total = 0
    n = len(data)
    for off in range(0, n, 2):
        if off in (216, 218):
            w = 0
        elif off + 1 < n:
            w = struct.unpack_from("<H", data, off)[0]
        else:
            w = data[off]
        total += w
        total = (total & 0xFFFF) + (total >> 16)
    total = (total & 0xFFFF) + (total >> 16)
    return total + n


def parse_and_verify_pe32plus(data: bytes, expect_machine: int, label: str) -> None:
    if len(data) < 1024 or data[:2] != b"MZ":
        raise RuntimeError(f"{label}: invalid DOS MZ header")
    lfanew = struct.unpack_from("<I", data, 0x3C)[0]
    if data[lfanew : lfanew + 4] != b"PE\x00\x00":
        raise RuntimeError(f"{label}: missing PE\\0\\0 signature at {lfanew:#x}")
    machine, nsects, _ts, _sym, _nsym, opt_sz, chars = struct.unpack_from(
        "<HHIIIHH", data, lfanew + 4
    )
    if machine != expect_machine:
        raise RuntimeError(f"{label}: machine {machine:#x} != {expect_machine:#x}")
    if nsects != 5 or opt_sz != 240 or (chars & 0x0022) != 0x0022:
        raise RuntimeError(f"{label}: bad COFF header nsects={nsects} opt_sz={opt_sz} chars={chars:#x}")

    opt = lfanew + 24
    magic = struct.unpack_from("<H", data, opt)[0]
    if magic != 0x020B:
        raise RuntimeError(f"{label}: not PE32+ (magic={magic:#x})")
    entry_rva = struct.unpack_from("<I", data, opt + 16)[0]
    img_base = struct.unpack_from("<Q", data, opt + 24)[0]
    checksum = struct.unpack_from("<I", data, opt + 64)[0]
    subsys, dll_chars = struct.unpack_from("<HH", data, opt + 68)
    ndirs = struct.unpack_from("<I", data, opt + 108)[0]
    if img_base != 0x140000000 or subsys != 3 or (dll_chars & 0x8160) != 0x8160 or ndirs < 16:
        raise RuntimeError(
            f"{label}: bad optional header base={img_base:#x} subsys={subsys} dll_chars={dll_chars:#x}"
        )
    recomp = compute_pe_checksum(data)
    if checksum != recomp:
        raise RuntimeError(f"{label}: checksum mismatch {checksum:#x} != {recomp:#x}")

    dirs = [struct.unpack_from("<II", data, opt + 112 + i * 8) for i in range(16)]
    idt_rva, idt_sz = dirs[1]
    pdata_rva, pdata_sz = dirs[3]
    reloc_rva, reloc_sz = dirs[5]
    iat_rva, iat_sz = dirs[12]

    sections: list[tuple[str, int, int, int, int, int]] = []
    sh_off = opt + opt_sz
    for i in range(nsects):
        raw_name = data[sh_off + i * 40 : sh_off + i * 40 + 8]
        name = raw_name.split(b"\x00", 1)[0].decode("ascii")
        vsz, rva, rsz, roff, _r1, _r2, _r3, sflags = struct.unpack_from(
            "<IIIIIIII", data, sh_off + i * 40 + 8
        )
        sections.append((name, vsz, rva, rsz, roff, sflags))

    def rva_to_off(rva: int) -> int:
        for _nm, _vsz, srva, srsz, sroff, _sf in sections:
            if srva <= rva < srva + srsz:
                return sroff + (rva - srva)
        raise RuntimeError(f"{label}: RVA {rva:#x} not mapped in any section")

    text_sec = sections[0]
    if text_sec[0] != ".text" or not (text_sec[2] <= entry_rva < text_sec[2] + text_sec[3]):
        raise RuntimeError(f"{label}: entrypoint {entry_rva:#x} outside .text")
    if (text_sec[5] & 0x20000020) != 0x20000020:
        raise RuntimeError(f"{label}: .text missing CNT_CODE|MEM_EXECUTE")

    ep_off = rva_to_off(entry_rva)
    if expect_machine == 0x8664:
        if data[ep_off : ep_off + 8] != bytes([0x48, 0x83, 0xEC, 0x28, 0x31, 0xC9, 0xFF, 0x15]):
            raise RuntimeError(f"{label}: unexpected x64 Win64 entrypoint prologue")
        disp = struct.unpack_from("<i", data, ep_off + 8)[0]
        target_rva = entry_rva + 12 + disp
        if target_rva != 0x2058:
            raise RuntimeError(f"{label}: x64 ExitProcess IAT call target {target_rva:#x} != 0x2058")
    else:
        insns = struct.unpack_from("<6I", data, ep_off)
        if insns[0] != 0xA9BF7BFD or insns[3] != 0xB0000010 or insns[4] != 0xF9402E10 or insns[5] != 0xD63F0200:
            raise RuntimeError(f"{label}: unexpected ARM64 AAPCS64 entrypoint instructions {[hex(x) for x in insns]}")

    if idt_rva == 0 or idt_sz < 40 or iat_rva == 0 or iat_sz < 104:
        raise RuntimeError(f"{label}: invalid import/IAT directories")
    idt_off = rva_to_off(idt_rva)
    dlls: list[str] = []
    imported_syms: list[str] = []
    cursor = idt_off
    while True:
        ilt_rva, _ts, _fc, name_rva, ft_rva = struct.unpack_from("<IIIII", data, cursor)
        if ilt_rva == 0 and name_rva == 0 and ft_rva == 0:
            break
        noff = rva_to_off(name_rva)
        dll_name = data[noff : data.index(b"\x00", noff)].decode("ascii")
        dlls.append(dll_name)
        if dll_name.lower() != "kernel32.dll":
            raise RuntimeError(f"{label}: forbidden non-KERNEL32 DLL import `{dll_name}`")
        ilt_off = rva_to_off(ilt_rva)
        iat_off = rva_to_off(ft_rva)
        k = 0
        while True:
            v_ilt = struct.unpack_from("<Q", data, ilt_off + k * 8)[0]
            v_iat = struct.unpack_from("<Q", data, iat_off + k * 8)[0]
            if v_ilt != v_iat:
                raise RuntimeError(f"{label}: ILT/IAT mismatch at slot {k}")
            if v_ilt == 0:
                break
            hn_off = rva_to_off(v_ilt)
            sym = data[hn_off + 2 : data.index(b"\x00", hn_off + 2)].decode("ascii")
            imported_syms.append(sym)
            k += 1
        cursor += 20

    if len(dlls) != 1 or dlls[0].lower() != "kernel32.dll":
        raise RuntimeError(f"{label}: expected ONLY KERNEL32.dll, got {dlls}")
    if tuple(imported_syms) != REQUIRED_KERNEL32_IMPORTS:
        raise RuntimeError(f"{label}: imported symbols {imported_syms} != {REQUIRED_KERNEL32_IMPORTS}")
    if pdata_rva != 0x3000 or pdata_sz == 0 or reloc_rva != 0x5000 or reloc_sz != 12:
        raise RuntimeError(f"{label}: invalid .pdata/.reloc directories")
    if expect_machine == 0xAA64:
        pd_off = rva_to_off(pdata_rva)
        fn_rva, xd_rva = struct.unpack_from("<II", data, pd_off)
        if fn_rva != 0x1000 or xd_rva != 0x2070:
            raise RuntimeError(f"{label}: unexpected ARM64 .pdata ({fn_rva:#x}, {xd_rva:#x})")
        xd_off = rva_to_off(xd_rva)
        want_xd = bytes([0x08, 0x00, 0x60, 0x08, 0xE1, 0x81, 0xE4, 0xE3])
        if data[xd_off : xd_off + 8] != want_xd:
            raise RuntimeError(
                f"{label}: unexpected ARM64 .xdata {data[xd_off : xd_off + 8].hex()} != {want_xd.hex()}"
            )


def run_negative_controls(x64_bytes: bytes) -> None:
    mut_crt = bytearray(x64_bytes)
    pos = mut_crt.find(b"KERNEL32.dll")
    assert pos > 0
    mut_crt[pos : pos + 12] = b"msvcrt.dll\x00\x00"
    struct.pack_into("<I", mut_crt, 216, compute_pe_checksum(bytes(mut_crt)))
    try:
        parse_and_verify_pe32plus(bytes(mut_crt), 0x8664, "neg-crt")
        raise AssertionError("CRT-injected PE unexpectedly passed!")
    except RuntimeError:
        pass

    mut_ck = bytearray(x64_bytes)
    mut_ck[216] ^= 0xFF
    try:
        parse_and_verify_pe32plus(bytes(mut_ck), 0x8664, "neg-ck")
        raise AssertionError("Bad-checksum PE unexpectedly passed!")
    except RuntimeError:
        pass

    mut_ep = bytearray(x64_bytes)
    struct.pack_into("<I", mut_ep, 128 + 24 + 16, 0x4000)
    struct.pack_into("<I", mut_ep, 216, compute_pe_checksum(bytes(mut_ep)))
    try:
        parse_and_verify_pe32plus(bytes(mut_ep), 0x8664, "neg-ep")
        raise AssertionError("Bad-entrypoint PE unexpectedly passed!")
    except RuntimeError:
        pass
    # P74 negative controls: unallowlisted rt_shim.c symbols without "rt_shim"/"libc" in their name
    # MUST be rejected by validate_k32_object_symbols and explicitly named in the error.
    base_defs = set(REQUIRED_K32_EXPORTS)
    base_undefs = set(ALLOWED_K32_EXTERNAL_UNDEFS)
    for stray in ("s1_print_int", "s1_vec_push", "s1_str_concat"):
        try:
            validate_k32_object_symbols(base_defs, base_undefs | {stray}, "neg-p74")
            raise AssertionError(f"Unallowlisted rt_shim symbol `{stray}` unexpectedly passed!")
        except RuntimeError as exc:
            if stray not in str(exc):
                raise AssertionError(f"P74 error did not name offending symbol `{stray}`: {exc}") from exc

    print(
        "[5/7] Independent PE32+ & P74 symbol-allowlist negative controls PASS "
        "(CRT injection, bad checksum, bad entrypoint, and unallowlisted rt_shim symbols rejected)"
    )


def run_native_rtg_suite(
    repo_root: Path, compiler: Path, cc_bin: str, rtg_dir: Path, rt_archive: Path, mock_o: Path
) -> None:
    scripts_dir = str(repo_root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import pure_zed_rt_link_helper as rt_helper  # noqa: E402

    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_zed = repo_root / "zed/prelude/rt_exports_win/rt_exp_win_rtg_tests.zed"
    rtg_o = rtg_dir / "rt_exp_win_rtg_tests.o"
    main_c = rtg_dir / "main_shim.c"
    main_o = rtg_dir / "main_shim.o"
    rtg_bin = rtg_dir / "z13_win_rtg_bin"

    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    rt_helper.normalize_entry_symbols(rtg_o, ("zed_main",))
    main_c.write_text(
        "extern void s1_init_argv(int,char**);\n"
        "extern long long zed_main(void);\n"
        "extern long long s1_verify_live_zero(void);\n"
        "int main(int c,char**v){s1_init_argv(c,v);int rc=(int)zed_main();return rc?rc:(s1_verify_live_zero()?0:86);}\n",
        encoding="utf-8",
    )
    run_cmd([cc_bin, "-O2", "-c", str(main_c), "-o", str(main_o)], cwd=repo_root)
    run_cmd(
        [cc_bin, "-O2", "-no-pie", str(main_o), str(rtg_o), str(mock_o), "-Wl,--start-group", str(rt_archive), "-Wl,--end-group", "-lpthread", "-ldl", "-lm", "-o", str(rtg_bin)],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    proc = run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env)
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
    print(
        "[6/7] Linux-mock RTG suite rt_exp_win_rtg_tests.zed PASS "
        "(Linux host ABI mocks, ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, rc=0, 0 leaks)"
    )


def run_q396_inplace_replacement_gate(
    repo_root: Path, cc_bin: str, k32_o: Path, mock_o: Path, work_dir: Path
) -> None:
    """Links rt_exp_win_kernel32.o IN PLACE OF rt_shim.c (ZERO rt_shim.c) and verifies Q396."""
    harness_c = work_dir / "q396_inplace.c"
    harness_o = work_dir / "q396_inplace.o"
    q396_bin = work_dir / "q396_inplace_bin"
    harness_c.write_text(Q396_INPLACE_HARNESS_C, encoding="utf-8")
    run_cmd([cc_bin, "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(harness_c), "-o", str(harness_o)], cwd=repo_root)
    run_cmd([cc_bin, "-O2", "-no-pie", str(harness_o), str(k32_o), str(mock_o), "-o", str(q396_bin)], cwd=repo_root)

    proc = run_cmd([str(q396_bin)], cwd=repo_root)
    if "Q396_INPLACE_OK:" not in proc.stdout:
        raise RuntimeError(f"Q396 in-place replacement check missing OK banner:\n{proc.stdout}")

    bad_proc = subprocess.run([str(q396_bin), "--bad-header"], cwd=repo_root, text=True, capture_output=True)
    if bad_proc.returncode != 134:
        raise RuntimeError(
            f"Q396 unknown-header abort failed: expected rc=134, got rc={bad_proc.returncode}\n"
            f"stdout={bad_proc.stdout}\nstderr={bad_proc.stderr}"
        )
    print(f"[7/7] Q396 in-place replacement gate PASS (ZERO rt_shim.c): {proc.stdout.strip()}; bad-hdr rc=134")


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Windows x64/ARM64 empty-stub PE32+ format & Linux-mock KERNEL32 bridge check."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get(
            "ZED_STAGE2_COMPILER",
            os.environ.get("ZEDC")
            or ("/tmp/stage2_latest" if os.path.exists("/tmp/stage2_latest") else "/working_dir/stage2_latest"),
        ),
    )
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    work_root = Path(tempfile.mkdtemp(prefix="z13_win_"))
    succeeded = False
    try:
        audit_style_and_check(repo_root, compiler)
        k32_o = work_root / "k32.o"
        audit_k32_object_symbols(repo_root, compiler, k32_o)

        scripts_dir = str(repo_root / "scripts")
        if scripts_dir not in sys.path:
            sys.path.insert(0, scripts_dir)
        import pure_zed_rt_link_helper as rt_helper  # noqa: E402

        pure_rt = rt_helper.resolve_or_build_pure_rt(
            repo_root, compiler, work_root / "pure_rt", jobs=4, json_mode=True
        )
        pe_work = work_root / "pe_work"
        x64_exe = work_root / "empty_stub_x64.exe"
        a64_exe = work_root / "empty_stub_arm64.exe"
        x64_bytes = emit_pe_from_pure_zed(
            repo_root, compiler, pure_rt, "WIN_PE_MACHINE_AMD64", pe_work, x64_exe
        )
        a64_bytes = emit_pe_from_pure_zed(
            repo_root, compiler, pure_rt, "WIN_PE_MACHINE_ARM64", pe_work, a64_exe
        )
        print(
            f"[3/7] Pure-Zed empty-stub PE32+ emission PASS: x86_64 ({len(x64_bytes)}B) + "
            f"ARM64 ({len(a64_bytes)}B) (ExitProcess(0) stub + 12 uncalled IAT thunks; no Zed runtime embedded)"
        )
        parse_and_verify_pe32plus(x64_bytes, 0x8664, "x86_64-windows-stub")
        parse_and_verify_pe32plus(a64_bytes, 0xAA64, "aarch64-windows-stub")
        if shutil.which("llvm-readobj"):
            run_cmd(["llvm-readobj", "--file-headers", "--coff-imports", str(x64_exe)], cwd=repo_root)
            run_cmd(["llvm-readobj", "--file-headers", "--coff-imports", str(a64_exe)], cwd=repo_root)
            a64_uw = run_cmd(["llvm-readobj", "--unwind", str(a64_exe)], cwd=repo_root).stdout
            for needle in (
                "FunctionLength: 32",
                "ExceptionData: No",
                "EpiloguePacked: Yes",
                "ByteCodeLength: 4",
                "mov fp, sp",
                "stp x29, x30, [sp, #-16]!",
                "ldp x29, x30, [sp], #16",
            ):
                if needle not in a64_uw:
                    raise RuntimeError(f"ARM64 llvm-readobj --unwind missing `{needle}`:\n{a64_uw}")
            if "ExceptionHandler" in a64_uw:
                raise RuntimeError(f"ARM64 llvm-readobj --unwind unexpectedly reports ExceptionHandler:\n{a64_uw}")
        print(
            "[4/7] Independent empty-stub PE32+ format audit PASS "
            "(x86_64 0x8664 & ARM64 0xAA64: KERNEL32.dll ONLY, 12 APIs, 0 CRT DLLs; empty stub only)"
        )
        run_negative_controls(x64_bytes)

        mock_c = work_root / "mock_k32.c"
        mock_o = work_root / "mock_k32.o"
        mock_c.write_text(MOCK_KERNEL32_HARNESS_C, encoding="utf-8")
        run_cmd([args.cc, "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(mock_c), "-o", str(mock_o)], cwd=repo_root)

        run_native_rtg_suite(repo_root, compiler, args.cc, work_root / "rtg", pure_rt[0], mock_o)
        run_q396_inplace_replacement_gate(repo_root, args.cc, k32_o, mock_o, work_root)
        succeeded = True
    finally:
        if succeeded:
            shutil.rmtree(work_root, ignore_errors=True)
        else:
            print(f"Preserving failed-run temp directory for diagnosis: {work_root}", file=sys.stderr)

    print(
        "WINDOWS_PE32PLUS_EMPTY_STUB_AND_LINUX_MOCK_K32_CHECK: ALL 7/7 GATES PASS "
        "(empty ExitProcess(0) PE32+ stubs validated on Linux + Linux-ELF k32 runtime tested in-place "
        "against C mocks with 0 leaks; Win64 ABI codegen & Windows/Wine execution NOT yet implemented)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
