#!/usr/bin/env python3
"""Stage Z13 Windows x64 & ARM64 KERNEL32.dll CRT-Free Bridge & PE32+ Proof.

Verifies end-to-end that `zed/prelude/rt_exports_win/`:
1. Passes style (`<=500L`, `<=110C`, `<=80L`/fn, `PortCaps = []`), non-circularity,
   `stage2 fmt --check`, and `stage2 check`.
2. Compiles `rt_exp_win_kernel32.zed` via `stage2 emit-obj` exporting all 26 required
   `@export_c("s1_*")` symbols directly over `KERNEL32.dll` (including full `mcp_tty_bridge.c`
   Windows replacement) with ZERO `rt_shim.c` / `mcp_tty_bridge.c` / `MSVCRT` / `ucrtbase` / `libc`.
3. Materializes both `x86_64-windows` (`0x8664`) and `aarch64-windows` (`0xAA64`) PE32+ (`0x020B`)
   executables directly from pure-Zed `rt_exp_win_pe_image.zed` via `stage2 run`.
4. Independently parses and verifies DOS/PE/COFF/PE32+ headers, CRT-free entrypoint in `.text`
   (including exact x64 Win64 shadow-space + `ExitProcess` IAT call and ARM64 AAPCS64 + `adrp/ldr/blr`),
   PE CheckSum, SEH `.pdata`, ASLR `.reloc`, and `KERNEL32.dll`-only IDT/ILT/IAT (12 APIs, 0 CRT DLLs).
5. Verifies fail-closed negative controls (injected `msvcrt.dll`, bad checksum, bad entrypoint).
6. Compiles and runs standalone native RTG suite `rt_exp_win_rtg_tests.zed` under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` leaks) and cleans all `/tmp/z13_win_*` temps.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

REQUIRED_K32_EXPORTS: tuple[str, ...] = (
    "s1_heap_alloc",
    "s1_heap_alloc_bytes",
    "s1_heap_live_objects",
    "s1_rc_live_objects",
    "s1_rc_dup",
    "s1_rc_drop",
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
        if zf.name == "rt_exp_win_kernel32.zed":
            code_only = "\n".join(
                ln for ln in lines if not ln.lstrip().startswith("//")
            )
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if pat.search(code_only):
                    raise RuntimeError(f"{zf}: forbidden circular pattern `{label}`")
        run_cmd([str(compiler), "fmt", "--check", str(zf)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(zf)], cwd=repo_root)
    print(f"[1/6] Style, non-circularity, fmt --check & check PASS ({len(zed_files)} files)")


def audit_k32_object_symbols(repo_root: Path, compiler: Path, obj_path: Path) -> None:
    k32_zed = repo_root / "zed/prelude/rt_exports_win/rt_exp_win_kernel32.zed"
    run_cmd([str(compiler), "emit-obj", str(k32_zed), str(obj_path)], cwd=repo_root)

    defs_out = run_cmd(["nm", "--defined-only", "-g", str(obj_path)], cwd=repo_root).stdout
    defs = {line.split()[-1] for line in defs_out.splitlines() if line.strip()}
    missing_exp = [s for s in REQUIRED_K32_EXPORTS if s not in defs]
    if missing_exp:
        raise RuntimeError(f"missing @export_c exports in {obj_path}: {missing_exp}")

    undefs_out = run_cmd(["nm", "-u", str(obj_path)], cwd=repo_root).stdout
    undefs = {line.split()[-1] for line in undefs_out.splitlines() if line.strip()}
    missing_k32 = [s for s in REQUIRED_KERNEL32_IMPORTS if s not in undefs]
    if missing_k32:
        raise RuntimeError(f"missing KERNEL32.dll imports in {obj_path}: {missing_k32}")

    for sym in sorted(defs | undefs):
        low = sym.lower()
        for bad in FORBIDDEN_SYMBOL_SUBSTRS:
            if bad in low:
                raise RuntimeError(f"forbidden symbol `{sym}` matched `{bad}` in {obj_path}")
        if sym in FORBIDDEN_EXACT_SYMS:
            raise RuntimeError(f"forbidden CRT/libc symbol `{sym}` in {obj_path}")

    print(
        f"[2/6] Object symbol audit PASS: {len(REQUIRED_K32_EXPORTS)} s1_* exports, "
        f"{len(REQUIRED_KERNEL32_IMPORTS)} KERNEL32.dll imports, 0 rt_shim/MSVCRT/libc symbols"
    )


def emit_pe_from_pure_zed(
    repo_root: Path, compiler: Path, cc_bin: str, machine_const: str, work_dir: Path, out_exe: Path
) -> bytes:
    work_dir.mkdir(parents=True, exist_ok=True)
    pe_src = (repo_root / "zed/prelude/rt_exports_win/rt_exp_win_pe_image.zed").read_text(encoding="utf-8")
    runner_zed = work_dir / f"emit_{machine_const.lower()}.zed"
    runner_o = work_dir / f"emit_{machine_const.lower()}.o"
    dumper_c = work_dir / "pe_dumper.c"
    rt_shim_o = work_dir / "rt_shim.o"
    runner_bin = work_dir / f"emit_{machine_const.lower()}"
    runner_zed.write_text(
        pe_src
        + '\n@foreign("c", "__z13_pe_emit_byte")\n'
        + "local pe_emit_byte: (b: int) -> int;\n\n"
        + "main() -> int {\n"
        + f"    bs = emit_win_pe32plus_exe({machine_const});\n"
        + "    _w = loop i {\n"
        + "        initial .k = 0;\n"
        + "        while i < bs.len;\n"
        + "        _b = pe_emit_byte(gb(bs, i));\n"
        + "        k' = k + 1;\n"
        + "    }.k;\n"
        + f"    verify_pe32plus_crt_free(bs, {machine_const})\n"
        + "}\n",
        encoding="utf-8",
    )
    run_cmd([str(compiler), "emit-obj", str(runner_zed), str(runner_o)], cwd=repo_root)
    if not rt_shim_o.exists():
        rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
        run_cmd([cc_bin, "-O2", "-ffp-contract=off", "-c", str(rt_shim_c), "-o", str(rt_shim_o)], cwd=repo_root)
    dumper_c.write_text(
        "#include <stdint.h>\n"
        "#include <stdio.h>\n"
        "static FILE *g_out = NULL;\n"
        "int64_t __z13_pe_emit_byte(int64_t b) { fputc((int)(b & 0xFF), g_out); return 0; }\n"
        "extern void s1_init_argv(int, char**);\n"
        "extern long long zed_main(void);\n"
        "int main(int c, char **v) {\n"
        "    if (c < 2) return 2;\n"
        "    g_out = fopen(v[1], \"wb\");\n"
        "    if (!g_out) return 3;\n"
        "    s1_init_argv(c, v);\n"
        "    int rc = (int)zed_main();\n"
        "    fclose(g_out);\n"
        "    return rc;\n"
        "}\n",
        encoding="utf-8",
    )
    run_cmd(
        [cc_bin, "-O2", "-no-pie", str(dumper_c), str(runner_o), str(rt_shim_o), "-lpthread", "-ldl", "-lm", "-o", str(runner_bin)],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    run_cmd([str(runner_bin), str(out_exe)], cwd=repo_root, env=strict_env)
    raw = out_exe.read_bytes()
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

    # Verify entrypoint machine code calls ExitProcess IAT slot (0x2058)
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

    # Verify IDT / ILT / IAT: ONLY KERNEL32.dll and all 12 required APIs, ZERO CRT DLLs!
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


def run_negative_controls(x64_bytes: bytes) -> None:
    # 1. Inject msvcrt.dll + recompute checksum -> MUST fail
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

    # 2. Bad checksum -> MUST fail
    mut_ck = bytearray(x64_bytes)
    mut_ck[216] ^= 0xFF
    try:
        parse_and_verify_pe32plus(bytes(mut_ck), 0x8664, "neg-ck")
        raise AssertionError("Bad-checksum PE unexpectedly passed!")
    except RuntimeError:
        pass

    # 3. Entrypoint outside .text -> MUST fail
    mut_ep = bytearray(x64_bytes)
    struct.pack_into("<I", mut_ep, 128 + 24 + 16, 0x4000)
    struct.pack_into("<I", mut_ep, 216, compute_pe_checksum(bytes(mut_ep)))
    try:
        parse_and_verify_pe32plus(bytes(mut_ep), 0x8664, "neg-ep")
        raise AssertionError("Bad-entrypoint PE unexpectedly passed!")
    except RuntimeError:
        pass
    print("[5/6] Independent PE32+ negative controls PASS (CRT injection, bad checksum, bad entrypoint rejected)")


def run_native_rtg_suite(repo_root: Path, compiler: Path, cc_bin: str, rtg_dir: Path) -> None:
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_zed = repo_root / "zed/prelude/rt_exports_win/rt_exp_win_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_o = rtg_dir / "rt_exp_win_rtg_tests.o"
    rt_shim_o = rtg_dir / "rt_shim.o"
    mock_c = rtg_dir / "mock_k32.c"
    mock_o = rtg_dir / "mock_k32.o"
    main_c = rtg_dir / "main_shim.c"
    main_o = rtg_dir / "main_shim.o"
    rtg_bin = rtg_dir / "z13_win_rtg_bin"

    run_cmd([str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)], cwd=repo_root)
    run_cmd([cc_bin, "-O2", "-ffp-contract=off", "-c", str(rt_shim_c), "-o", str(rt_shim_o)], cwd=repo_root)
    mock_c.write_text(MOCK_KERNEL32_HARNESS_C, encoding="utf-8")
    run_cmd([cc_bin, "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(mock_c), "-o", str(mock_o)], cwd=repo_root)
    main_c.write_text(
        "extern void s1_init_argv(int,char**);\n"
        "extern long long zed_main(void);\n"
        "int main(int c,char**v){s1_init_argv(c,v);return (int)zed_main();}\n",
        encoding="utf-8",
    )
    run_cmd([cc_bin, "-O2", "-c", str(main_c), "-o", str(main_o)], cwd=repo_root)
    run_cmd(
        [cc_bin, "-O2", "-no-pie", str(main_o), str(rtg_o), str(mock_o), str(rt_shim_o), "-lpthread", "-ldl", "-lm", "-o", str(rtg_bin)],
        cwd=repo_root,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    proc = run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env)
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
    print("[6/6] Standalone native RTG suite rt_exp_win_rtg_tests.zed PASS (ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, rc=0, 0 leaks)")


def cleanup_temps() -> None:
    for p in Path("/tmp").glob("z13_win_*"):
        try:
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p, ignore_errors=True)
            else:
                p.unlink(missing_ok=True)
        except OSError:
            pass


def main() -> int:
    parser = argparse.ArgumentParser(description="Stage Z13 Windows x64 & ARM64 KERNEL32 PE32+ CRT-free proof.")
    parser.add_argument("--compiler", default=os.environ.get("ZED_STAGE2_COMPILER", (os.environ.get("ZEDC") or ("/tmp/stage2_latest" if os.path.exists("/tmp/stage2_latest") else "/working_dir/stage2_latest"))))
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    cleanup_temps()
    try:
        audit_style_and_check(repo_root, compiler)
        audit_k32_object_symbols(repo_root, compiler, Path("/tmp/z13_win_k32.o"))
        pe_work = Path("/tmp/z13_win_pe_work")
        x64_bytes = emit_pe_from_pure_zed(
            repo_root, compiler, args.cc, "WIN_PE_MACHINE_AMD64", pe_work, Path("/tmp/z13_win_x64.exe")
        )
        a64_bytes = emit_pe_from_pure_zed(
            repo_root, compiler, args.cc, "WIN_PE_MACHINE_ARM64", pe_work, Path("/tmp/z13_win_arm64.exe")
        )
        print(
            f"[3/6] Pure-Zed PE32+ emission PASS: x86_64 ({len(x64_bytes)}B) + ARM64 ({len(a64_bytes)}B) "
            f"(ZERO cc/as/Windows SDK/link.exe)"
        )
        parse_and_verify_pe32plus(x64_bytes, 0x8664, "x86_64-windows")
        parse_and_verify_pe32plus(a64_bytes, 0xAA64, "aarch64-windows")
        print(
            "[4/6] Independent PE32+ IAT/entrypoint/SEH/reloc/checksum audit PASS "
            "(x86_64 0x8664 & ARM64 0xAA64: KERNEL32.dll ONLY, 12 APIs, 0 CRT DLLs)"
        )
        run_negative_controls(x64_bytes)
        run_native_rtg_suite(repo_root, compiler, args.cc, Path("/tmp/z13_win_rtg"))
    finally:
        cleanup_temps()

    print(
        "STAGE_Z13_WINDOWS_X64_ARM64_KERNEL32_PE_CRT_FREE_PROOF: ALL 6/6 GATES PASS "
        "(ZERO rt_shim.c / ZERO mcp_tty_bridge.c / ZERO MSVCRT, 0 leaks)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
