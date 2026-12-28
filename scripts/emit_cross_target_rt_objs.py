#!/usr/bin/env python3
"""Zero-C-Shim Cross-Target Tier-0 Relocatable Runtime & Startup Object Emitter.

Emits bit-exact, C-compiler-free Tier-0 relocatable object units (`zed_start.o`,
`z20a_prims.o`, `z20a_bi_trampolines.o`) plus optional linker stub files (`.tbd` / `.def`)
for all 6 non-`x86_64-linux` native Zero-C-Shim targets:

  - `aarch64-linux`:   ELF64 ET_REL (EM_AARCH64=183, svc #0, asm-generic syscall xlat)
  - `riscv64-linux`:   ELF64 ET_REL (EM_RISCV=243, e_flags=4 double-float ABI, ecall)
  - `x86_64-macos`:    Mach-O 64 MH_OBJECT (CPU_TYPE_X86_64, _main -> libSystem.B.dylib)
  - `aarch64-macos`:   Mach-O 64 MH_OBJECT (CPU_TYPE_ARM64,  _main -> libSystem.B.dylib)
  - `x86_64-windows`:  COFF64 .obj (0x8664, mainCRTStartup -> kernel32/ws2_32/bcrypt)
  - `aarch64-windows`: COFF64 .obj (0xAA64, mainCRTStartup -> kernel32/ws2_32/bcrypt)

Mirrors `zed/prelude/rt_exports_s1_os/{s1_os_cross_target_spec,s1_os_linux_arm64_rv64_rel,
s1_os_macos_win_obj}.zed` with ZERO C compiler invocations, ZERO legacy C shims, and ZERO libc/CRT.
"""

from __future__ import annotations

import argparse
import pathlib
import struct
import sys

# =========================================================================
# Shared Runtime Constants (Exact Parity with x86_64-linux Z20a ABI)
# =========================================================================

# BigInt tag prefix: top 40 bits == 0x5A45444249 ("ZEDBI"), low 24 bits == slot
ZEDBI_TAG_HI40 = 0x5A45444249
ZEDBI_TAG_SHIFTED = 0x5A45444249000000
ZEDBI_SLOT_MAGIC = 0x5A4544424A000001
Z13_BI_TAG_SHIFTED = 0x5A45445A42000000

# State layout inside g_s1_live_objects (4096B .bss):
#   +0x000: live_objects count
#   +0x020: g_s1_argv_argc
#   +0x028: g_s1_argv_ptr
#   +0xa40: g_s1_bigint_active shadow flag
#   +0xa48: ZEDBI slot table base pointer
#   +0xa50: ZEDBI slot table capacity
ST_ARGC_OFF = 0x20
ST_ARGV_OFF = 0x28
ST_BI_ACTIVE_OFF = 0xA40
ST_BI_TBL_PTR_OFF = 0xA48
ST_BI_TBL_CAP_OFF = 0xA50
BSS_LIVE_SIZE = 4096
BSS_SLAB_OFF = 4096
BSS_SLAB_SIZE = 256
BSS_TOTAL_SIZE = BSS_LIVE_SIZE + BSS_SLAB_SIZE

# .data layout matching x64 prims.o:
#   +0x00 (40B): g_z13_empty_arr  (-1, 0x4001, 0, 0, 0); payload ptr = +16
#   +0x28 (32B): g_z13_empty_str  (-1, 0x8000, 0, 0);    payload ptr = +16
PRIMS_DATA_BYTES = struct.pack("<qQqqqqQqq", -1, 0x4001, 0, 0, 0, -1, 0x8000, 0, 0)
assert len(PRIMS_DATA_BYTES) == 72

# Linux x86_64 -> asm-generic (aarch64 / riscv64) syscall translation table.
# Matches zed/prelude/rt_exports_s1_os/s1_os_cross_target_spec.zed 1:1.
LINUX_X64_TO_GENERIC_DIRECT: list[tuple[int, int]] = [
    (0, 63),     # read
    (1, 64),     # write
    (3, 57),     # close
    (5, 80),     # fstat
    (9, 222),    # mmap
    (10, 226),   # mprotect
    (11, 215),   # munmap
    (16, 29),    # ioctl
    (17, 67),    # pread64
    (35, 101),   # nanosleep
    (39, 172),   # getpid
    (59, 221),   # execve
    (61, 260),   # wait4
    (74, 82),    # fsync
    (79, 17),    # getcwd
    (217, 61),   # getdents64
    (228, 113),  # clock_gettime
    (231, 94),   # exit_group
    (257, 56),   # openat
    (258, 34),   # mkdirat
    (262, 79),   # newfstatat
    (263, 35),   # unlinkat
    (298, 241),  # perf_event_open
    (332, 291),  # statx
]
# Legacy x86_64 syscalls requiring argument remapping on asm-generic:
#   57 (fork)     -> clone(220, SIGCHLD=17, 0, 0, 0, 0)
#   82 (rename)   -> renameat(38, AT_FDCWD=-100, a0, AT_FDCWD=-100, a1, 0)
#   89 (readlink) -> readlinkat(78, AT_FDCWD=-100, a0, a1, a2, 0)
#   90 (chmod)    -> fchmodat(53, AT_FDCWD=-100, a0, a1, 0, 0)

MACOS_LIBSYSTEM_TBD = """--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64-macos ]
install-name:    '/usr/lib/libSystem.B.dylib'
current-version: 1351
exports:
  - targets:     [ x86_64-macos, arm64-macos ]
    symbols:     [ dyld_stub_binder, __exit, _mmap, _munmap, _mprotect, _write, _read,
                   _open, _close, _ioctl, _clock_gettime, _pthread_jit_write_protect_np,
                   ___error, _fstat, _stat, _mkdir, _unlink, _rename, _getcwd, _fork,
                   _execve, _waitpid, _getpid, _nanosleep, _fsync, _readlink, _chmod,
                   _dlopen, _dlsym, _dlclose, _dlerror ]
...
"""

WIN_IMPORT_DEFS: dict[str, list[str]] = {
    "kernel32.dll": [
        "ExitProcess",
        "VirtualAlloc",
        "VirtualFree",
        "VirtualProtect",
        "WriteFile",
        "ReadFile",
        "GetStdHandle",
        "CreateFileA",
        "CloseHandle",
        "GetCurrentProcessId",
        "GetLastError",
        "Sleep",
        "QueryPerformanceCounter",
        "QueryPerformanceFrequency",
        "GetCommandLineW",
        "LoadLibraryA",
        "GetProcAddress",
        "FreeLibrary",
        "GetConsoleMode",
        "SetConsoleMode",
        "GetConsoleScreenBufferInfo",
        "FlushFileBuffers",
        "GetCurrentDirectoryA",
        "CreateDirectoryA",
        "DeleteFileA",
        "MoveFileExA",
    ],
    "ws2_32.dll": [
        "WSAStartup",
        "WSACleanup",
        "socket",
        "closesocket",
        "connect",
        "bind",
        "listen",
        "accept",
        "send",
        "recv",
    ],
    "bcrypt.dll": [
        "BCryptGenRandom",
    ],
}


def align_up(v: int, a: int) -> int:
    return (v + a - 1) & ~(a - 1)


# =========================================================================
# Generic ELF64 ET_REL Serializer
# =========================================================================

class Elf64RelBuilder:
    def __init__(self, e_machine: int, e_flags: int = 0) -> None:
        self.e_machine = e_machine
        self.e_flags = e_flags
        self.text = bytearray()
        self.data = bytearray()
        self.bss_size = 0
        # local_syms: list of (name, st_type, shndx, value, size)
        self.local_syms: list[tuple[str, int, int, int, int]] = []
        # global_syms: list of (name, st_type, shndx, value, size)
        self.global_syms: list[tuple[str, int, int, int, int]] = []
        self._global_map: dict[str, int] = {}
        # relas: list of (r_offset, sym_name, is_local, r_type, r_addend)
        self.relas: list[tuple[int, str, bool, int, int]] = []

    def add_local_sym(self, name: str, st_type: int, shndx: int, value: int, size: int = 0) -> None:
        self.local_syms.append((name, st_type, shndx, value, size))

    def add_global_def(self, name: str, st_type: int, shndx: int, value: int, size: int = 0) -> None:
        if name in self._global_map:
            idx = self._global_map[name]
            self.global_syms[idx] = (name, st_type, shndx, value, size)
        else:
            self._global_map[name] = len(self.global_syms)
            self.global_syms.append((name, st_type, shndx, value, size))

    def ensure_undef(self, name: str) -> None:
        if name not in self._global_map:
            self._global_map[name] = len(self.global_syms)
            self.global_syms.append((name, 0, 0, 0, 0))

    def add_rela(self, r_offset: int, sym_name: str, r_type: int, r_addend: int = 0, is_local: bool = False) -> None:
        if not is_local:
            self.ensure_undef(sym_name)
        self.relas.append((r_offset, sym_name, is_local, r_type, r_addend))

    def build(self) -> bytes:
        # Sections:
        #   0: NULL
        #   1: .text
        #   2: .rela.text
        #   3: .data
        #   4: .bss
        #   5: .note.GNU-stack
        #   6: .symtab
        #   7: .strtab
        #   8: .shstrtab
        has_data = len(self.data) > 0
        has_bss = self.bss_size > 0
        # Keep fixed section indices for simple, clean ELF64 layout when data/bss present;
        # omit .data/.bss for minimal zed_start.o so it matches pure-Zed emitter byte-for-byte!
        if not has_data and not has_bss:
            return self._build_minimal_text_only()

        sh_names = ["", ".text", ".rela.text", ".data", ".bss", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"]
        shstr = bytearray(b"\x00")
        sh_offs = [0]
        for nm in sh_names[1:]:
            sh_offs.append(len(shstr))
            shstr.extend(nm.encode("ascii") + b"\x00")

        strtab = bytearray(b"\x00")
        symtab = bytearray(24)  # STN_UNDEF
        local_idx: dict[str, int] = {}
        global_idx: dict[str, int] = {}
        cur_idx = 1

        for name, st_type, shndx, val, sz in self.local_syms:
            nm_off = len(strtab)
            strtab.extend(name.encode("ascii") + b"\x00")
            symtab.extend(struct.pack("<IBBHQQ", nm_off, (0 << 4) | (st_type & 0xF), 0, shndx, val, sz))
            local_idx[name] = cur_idx
            cur_idx += 1

        first_global = cur_idx
        for name, st_type, shndx, val, sz in self.global_syms:
            nm_off = len(strtab)
            strtab.extend(name.encode("ascii") + b"\x00")
            symtab.extend(struct.pack("<IBBHQQ", nm_off, (1 << 4) | (st_type & 0xF), 0, shndx, val, sz))
            global_idx[name] = cur_idx
            cur_idx += 1

        rela_bs = bytearray()
        for r_off, sym_name, is_loc, r_type, r_add in self.relas:
            sidx = local_idx[sym_name] if is_loc else global_idx[sym_name]
            r_info = (sidx << 32) | (r_type & 0xFFFFFFFF)
            rela_bs.extend(struct.pack("<QQq", r_off, r_info, r_add))

        text_off = 64
        data_off = align_up(text_off + len(self.text), 8)
        rela_off = align_up(data_off + len(self.data), 8)
        sym_off = align_up(rela_off + len(rela_bs), 8)
        str_off = sym_off + len(symtab)
        shstr_off = str_off + len(strtab)
        shoff = align_up(shstr_off + len(shstr), 8)

        out = bytearray()
        out.extend(
            struct.pack(
                "<16sHHIQQQIHHHHHH",
                b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
                1, self.e_machine, 1, 0, 0, shoff, self.e_flags,
                64, 0, 0, 64, 9, 8,
            )
        )
        out.extend(self.text)
        out.extend(b"\x00" * (data_off - len(out)))
        out.extend(self.data)
        out.extend(b"\x00" * (rela_off - len(out)))
        out.extend(rela_bs)
        out.extend(b"\x00" * (sym_off - len(out)))
        out.extend(symtab)
        out.extend(strtab)
        out.extend(shstr)
        out.extend(b"\x00" * (shoff - len(out)))

        def shdr(name_off: int, sh_type: int, flags: int, off: int, sz: int, link: int, info: int, align: int, entsz: int) -> bytes:
            return struct.pack("<IIQQQQIIQQ", name_off, sh_type, flags, 0, off, sz, link, info, align, entsz)

        out.extend(shdr(0, 0, 0, 0, 0, 0, 0, 0, 0))
        out.extend(shdr(sh_offs[1], 1, 6, text_off, len(self.text), 0, 0, 4, 0))
        out.extend(shdr(sh_offs[2], 4, 0x40, rela_off, len(rela_bs), 6, 1, 8, 24))
        out.extend(shdr(sh_offs[3], 1, 3, data_off, len(self.data), 0, 0, 8, 0))
        out.extend(shdr(sh_offs[4], 8, 3, rela_off, self.bss_size, 0, 0, 16, 0))
        out.extend(shdr(sh_offs[5], 1, 0, sym_off, 0, 0, 0, 1, 0))
        out.extend(shdr(sh_offs[6], 2, 0, sym_off, len(symtab), 7, first_global, 8, 24))
        out.extend(shdr(sh_offs[7], 3, 0, str_off, len(strtab), 0, 0, 1, 0))
        out.extend(shdr(sh_offs[8], 3, 0, shstr_off, len(shstr), 0, 0, 1, 0))
        return bytes(out)

    def _build_minimal_text_only(self) -> bytes:
        sh_names = ["", ".text", ".rela.text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"]
        shstr = bytearray(b"\x00")
        sh_offs = [0]
        for nm in sh_names[1:]:
            sh_offs.append(len(shstr))
            shstr.extend(nm.encode("ascii") + b"\x00")

        strtab = bytearray(b"\x00")
        symtab = bytearray(24)
        global_idx: dict[str, int] = {}
        cur_idx = 1
        for name, st_type, shndx, val, sz in self.global_syms:
            nm_off = len(strtab)
            strtab.extend(name.encode("ascii") + b"\x00")
            symtab.extend(struct.pack("<IBBHQQ", nm_off, (1 << 4) | (st_type & 0xF), 0, shndx, val, sz))
            global_idx[name] = cur_idx
            cur_idx += 1

        rela_bs = bytearray()
        for r_off, sym_name, _is_loc, r_type, r_add in self.relas:
            sidx = global_idx[sym_name]
            rela_bs.extend(struct.pack("<QQq", r_off, (sidx << 32) | (r_type & 0xFFFFFFFF), r_add))

        text_off = 64
        rela_off = align_up(text_off + len(self.text), 8)
        sym_off = align_up(rela_off + len(rela_bs), 8)
        str_off = sym_off + len(symtab)
        shstr_off = str_off + len(strtab)
        shoff = align_up(shstr_off + len(shstr), 8)

        out = bytearray()
        out.extend(
            struct.pack(
                "<16sHHIQQQIHHHHHH",
                b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
                1, self.e_machine, 1, 0, 0, shoff, self.e_flags,
                64, 0, 0, 64, 7, 6,
            )
        )
        out.extend(self.text)
        out.extend(b"\x00" * (rela_off - len(out)))
        out.extend(rela_bs)
        out.extend(b"\x00" * (sym_off - len(out)))
        out.extend(symtab)
        out.extend(strtab)
        out.extend(shstr)
        out.extend(b"\x00" * (shoff - len(out)))

        def shdr(name_off: int, sh_type: int, flags: int, off: int, sz: int, link: int, info: int, align: int, entsz: int) -> bytes:
            return struct.pack("<IIQQQQIIQQ", name_off, sh_type, flags, 0, off, sz, link, info, align, entsz)

        out.extend(shdr(0, 0, 0, 0, 0, 0, 0, 0, 0))
        out.extend(shdr(sh_offs[1], 1, 6, text_off, len(self.text), 0, 0, 4, 0))
        out.extend(shdr(sh_offs[2], 4, 0x40, rela_off, len(rela_bs), 4, 1, 8, 24))
        out.extend(shdr(sh_offs[3], 1, 0, sym_off, 0, 0, 0, 1, 0))
        out.extend(shdr(sh_offs[4], 2, 0, sym_off, len(symtab), 5, 1, 8, 24))
        out.extend(shdr(sh_offs[5], 3, 0, str_off, len(strtab), 0, 0, 1, 0))
        out.extend(shdr(sh_offs[6], 3, 0, shstr_off, len(shstr), 0, 0, 1, 0))
        return bytes(out)


# =========================================================================
# AArch64 Instruction Encoders (Shared by aarch64-linux/macos/windows)
# =========================================================================

R_AARCH64_ADR_PREL_PG_HI21 = 275
R_AARCH64_ADD_ABS_LO12_NC = 277
R_AARCH64_CALL26 = 283
R_AARCH64_LDST64_ABS_LO12_NC = 286


def a64_movz(rd: int, imm16: int, hw: int = 0) -> int:
    return 0xD2800000 | ((hw & 3) << 21) | ((imm16 & 0xFFFF) << 5) | (rd & 31)


def a64_movk(rd: int, imm16: int, hw: int) -> int:
    return 0xF2800000 | ((hw & 3) << 21) | ((imm16 & 0xFFFF) << 5) | (rd & 31)


def a64_movn(rd: int, imm16: int, hw: int = 0) -> int:
    return 0x92800000 | ((hw & 3) << 21) | ((imm16 & 0xFFFF) << 5) | (rd & 31)


def a64_movr(rd: int, rm: int) -> int:
    return 0xAA0003E0 | ((rm & 31) << 16) | (rd & 31)


def a64_addi(rd: int, rn: int, imm12: int) -> int:
    return 0x91000000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)


def a64_subi(rd: int, rn: int, imm12: int) -> int:
    return 0xD1000000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)


def a64_cmpi(rn: int, imm12: int) -> int:
    return 0xF1000000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | 31


def a64_cmni(rn: int, imm12: int) -> int:
    return 0xB1000000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | 31


def a64_ldr64(rt: int, rn: int, byte_off: int = 0) -> int:
    assert byte_off >= 0 and (byte_off % 8) == 0
    return 0xF9400000 | (((byte_off >> 3) & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)


def a64_str64(rt: int, rn: int, byte_off: int = 0) -> int:
    assert byte_off >= 0 and (byte_off % 8) == 0
    return 0xF9000000 | (((byte_off >> 3) & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)


def a64_ldur64(rt: int, rn: int, simm9: int) -> int:
    return 0xF8400000 | ((simm9 & 0x1FF) << 12) | ((rn & 31) << 5) | (rt & 31)


def a64_ldr64_reg_lsl3(rt: int, rn: int, rm: int) -> int:
    # ldr Xt, [Xn, Xm, lsl #3]
    return 0xF8607800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)


def a64_ldrb(rt: int, rn: int) -> int:
    return 0x39400000 | ((rn & 31) << 5) | (rt & 31)


def a64_strb(rt: int, rn: int) -> int:
    return 0x39000000 | ((rn & 31) << 5) | (rt & 31)


def a64_addr(rd: int, rn: int, rm: int) -> int:
    return 0x8B000000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_addsr(rd: int, rn: int, rm: int) -> int:
    return 0xAB000000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_subsr(rd: int, rn: int, rm: int) -> int:
    return 0xEB000000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_cmpr(rn: int, rm: int) -> int:
    return a64_subsr(31, rn, rm)


def a64_andr(rd: int, rn: int, rm: int) -> int:
    return 0x8A000000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_orrr(rd: int, rn: int, rm: int) -> int:
    return 0xAA000000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_eorr(rd: int, rn: int, rm: int) -> int:
    return 0xCA000000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_mul(rd: int, rn: int, rm: int) -> int:
    return 0x9B007C00 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_smulh(rd: int, rn: int, rm: int) -> int:
    return 0x9B407C00 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_sdiv(rd: int, rn: int, rm: int) -> int:
    return 0x9AC00C00 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_msub(rd: int, rn: int, rm: int, ra: int) -> int:
    return 0x9B008000 | ((rm & 31) << 16) | ((ra & 31) << 10) | ((rn & 31) << 5) | (rd & 31)


def a64_lsri(rd: int, rn: int, shift: int) -> int:
    # ubfm Xd, Xn, #shift, #63
    return 0xD340FC00 | ((shift & 63) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_asri(rd: int, rn: int, shift: int) -> int:
    # sbfm Xd, Xn, #shift, #63
    return 0x9340FC00 | ((shift & 63) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_lslv(rd: int, rn: int, rm: int) -> int:
    return 0x9AC02000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_asrv(rd: int, rn: int, rm: int) -> int:
    return 0x9AC02800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)


def a64_and_low24(rd: int, rn: int) -> int:
    # ubfm Xd, Xn, #0, #23  (exact zero-extension of low 24 bits)
    return 0xD3405C00 | ((rn & 31) << 5) | (rd & 31)


def a64_cset(rd: int, cond: int) -> int:
    return 0x9A9F07E0 | (((cond ^ 1) & 15) << 12) | (rd & 31)


def a64_cbz(rt: int, rel_w: int) -> int:
    return 0xB4000000 | ((rel_w & 0x7FFFF) << 5) | (rt & 31)


def a64_cbnz(rt: int, rel_w: int) -> int:
    return 0xB5000000 | ((rel_w & 0x7FFFF) << 5) | (rt & 31)


def a64_cbnz32(rt: int, rel_w: int) -> int:
    return 0x35000000 | ((rel_w & 0x7FFFF) << 5) | (rt & 31)


def a64_bcond(cond: int, rel_w: int) -> int:
    return 0x54000000 | ((rel_w & 0x7FFFF) << 5) | (cond & 15)


def a64_b(rel_w: int) -> int:
    return 0x14000000 | (rel_w & 0x3FFFFFF)


def a64_bl(rel_w: int = 0) -> int:
    return 0x94000000 | (rel_w & 0x3FFFFFF)


def a64_ldaxr(rt: int, rn: int) -> int:
    return 0xC85FFC00 | ((rn & 31) << 5) | (rt & 31)


def a64_stlxr(rs: int, rt: int, rn: int) -> int:
    return 0xC800FC00 | ((rs & 31) << 16) | ((rn & 31) << 5) | (rt & 31)


def a64_adrp(rd: int) -> int:
    return 0x90000000 | (rd & 31)


def a64_stp_pre(r1: int, r2: int, neg_bytes: int) -> int:
    imm7 = ((-neg_bytes) // 8) & 0x7F
    return 0xA9800000 | (imm7 << 15) | ((r2 & 31) << 10) | (31 << 5) | (r1 & 31)


def a64_ldp_post(r1: int, r2: int, pos_bytes: int) -> int:
    imm7 = (pos_bytes // 8) & 0x7F
    return 0xA8C00000 | (imm7 << 15) | ((r2 & 31) << 10) | (31 << 5) | (r1 & 31)


def a64_li64(rd: int, val: int) -> list[int]:
    val &= (1 << 64) - 1
    out = [a64_movz(rd, val & 0xFFFF, 0)]
    for hw in (1, 2, 3):
        part = (val >> (16 * hw)) & 0xFFFF
        if part:
            out.append(a64_movk(rd, part, hw))
    return out


A64_RET = 0xD65F03C0
A64_SVC0 = 0xD4000001
A64_BRK0 = 0xD4200000
A64_SCVTF_D0_X0 = 0x9E620000
A64_FMOV_D0_X0 = 0x9E670000
A64_FMOV_X0_D0 = 0x9E660000
# Condition codes: EQ=0, NE=1, CS/HS=2, CC/LO=3, MI=4, PL=5, VS=6, VC=7, GE=10, LT=11, GT=12, LE=13


class A64Asm:
    def __init__(self) -> None:
        self.words: list[int] = []
        self.labels: dict[str, int] = {}
        self.fixups: list[tuple[int, str, str, int]] = []  # (word_idx, kind, label, reg_or_cond)
        self.relocs: list[tuple[int, str, int, int]] = []  # (byte_off, sym, rel_type, addend)

    def pos_w(self) -> int:
        return len(self.words)

    def pos_b(self) -> int:
        return len(self.words) * 4

    def label(self, name: str) -> None:
        self.labels[name] = len(self.words)

    def emit(self, *ws: int) -> None:
        self.words.extend(ws)

    def emit_li64(self, rd: int, val: int) -> None:
        self.words.extend(a64_li64(rd, val))

    def b(self, lbl: str) -> None:
        self.fixups.append((len(self.words), "b", lbl, 0))
        self.words.append(0)

    def bl_local(self, lbl: str) -> None:
        self.fixups.append((len(self.words), "bl", lbl, 0))
        self.words.append(0)

    def bcond(self, cond: int, lbl: str) -> None:
        self.fixups.append((len(self.words), "bcond", lbl, cond))
        self.words.append(0)

    def cbz(self, rt: int, lbl: str) -> None:
        self.fixups.append((len(self.words), "cbz", lbl, rt))
        self.words.append(0)

    def cbnz(self, rt: int, lbl: str) -> None:
        self.fixups.append((len(self.words), "cbnz", lbl, rt))
        self.words.append(0)

    def bl_sym(self, sym: str, rel_type: int = R_AARCH64_CALL26) -> None:
        self.relocs.append((len(self.words) * 4, sym, rel_type, 0))
        self.words.append(a64_bl(0))

    def adr_sym(
        self, rd: int, sym: str, addend: int = 0,
        hi_rel: int = R_AARCH64_ADR_PREL_PG_HI21, lo_rel: int = R_AARCH64_ADD_ABS_LO12_NC,
    ) -> None:
        self.relocs.append((len(self.words) * 4, sym, hi_rel, addend))
        self.words.append(a64_adrp(rd))
        self.relocs.append((len(self.words) * 4, sym, lo_rel, addend))
        self.words.append(a64_addi(rd, rd, 0))

    def finish(self) -> bytes:
        for widx, kind, lbl, aux in self.fixups:
            rel = self.labels[lbl] - widx
            if kind == "b":
                self.words[widx] = a64_b(rel)
            elif kind == "bl":
                self.words[widx] = a64_bl(rel)
            elif kind == "bcond":
                self.words[widx] = a64_bcond(aux, rel)
            elif kind == "cbz":
                self.words[widx] = a64_cbz(aux, rel)
            elif kind == "cbnz":
                self.words[widx] = a64_cbnz(aux, rel)
            else:
                raise AssertionError(kind)
        return struct.pack(f"<{len(self.words)}I", *self.words)


# =========================================================================
# 1. aarch64-linux Relocatable Objects (start, prims, trampolines)
# =========================================================================

def emit_arm64_linux_start_obj() -> bytes:
    """Bit-identical to zed/prelude/rt_exports_s1_os/s1_os_linux_arm64_rv64_rel.zed."""
    b = Elf64RelBuilder(183, 0)
    ws = [
        0xF94003E0, 0x910023E1, 0xD280001D, 0x910003E2, 0x927CEC42, 0x9100005F,
        0x94000000, 0xD2800000, 0x94000000, 0x94000000, 0xAA0003F3, 0x94000000,
        0xB5000040, 0xD2800AD3, 0xAA1303E0, 0xD2800BC8, 0xD4000001, 0xD4200000,
    ]
    b.text.extend(struct.pack(f"<{len(ws)}I", *ws))
    b.add_global_def("_start", 2, 1, 0, len(b.text))
    for off, sym in ((24, "s1_init_argv"), (32, "zed_main"), (36, "s1_int_return_main"), (44, "s1_verify_live_zero")):
        b.add_rela(off, sym, R_AARCH64_CALL26, 0)
    return b.build()


def emit_arm64_linux_prims_obj() -> bytes:
    a = A64Asm()
    fns: list[tuple[str, int, int]] = []

    def begin(name: str) -> int:
        return a.pos_b()

    def end(name: str, st: int) -> None:
        fns.append((name, st, a.pos_b() - st))

    # Memory primitives
    st = begin("__rt_load_u64")
    a.emit(a64_ldr64(0, 0, 0), A64_RET)
    end("__rt_load_u64", st)
    fns.append(("__rt_load_i64", st, 8))

    st = begin("__rt_store_u64")
    a.emit(a64_str64(1, 0, 0), a64_movz(0, 0), A64_RET)
    end("__rt_store_u64", st)
    fns.append(("__rt_store_i64", st, 12))

    st = begin("__rt_load_u8")
    a.emit(a64_ldrb(0, 0), A64_RET)
    end("__rt_load_u8", st)

    st = begin("__rt_store_u8")
    a.emit(a64_strb(1, 0), a64_movz(0, 0), A64_RET)
    end("__rt_store_u8", st)

    # Atomic fetch-add (returns old value, matching x64 lock xadd)
    st = begin("__rt_atomic_add_u64")
    a.emit(
        a64_ldaxr(2, 0),
        a64_addr(3, 2, 1),
        a64_stlxr(4, 3, 0),
        a64_cbnz32(4, -3),
        a64_movr(0, 2),
        A64_RET,
    )
    end("__rt_atomic_add_u64", st)

    # __rt_syscall6(x64_nr=x0, a0=x1, a1=x2, a2=x3, a3=x4, a4=x5, a5=x6)
    st = begin("__rt_syscall6")
    a.emit(
        a64_movr(9, 0),   # x9 = x64_nr
        a64_movr(0, 1),   # x0 = a0
        a64_movr(1, 2),   # x1 = a1
        a64_movr(2, 3),   # x2 = a2
        a64_movr(3, 4),   # x3 = a3
        a64_movr(4, 5),   # x4 = a4
        a64_movr(5, 6),   # x5 = a5
    )
    for x64_nr, gen_nr in LINUX_X64_TO_GENERIC_DIRECT:
        lbl_next = f"sys_nxt_{x64_nr}"
        a.emit(a64_cmpi(9, x64_nr))
        a.bcond(1, lbl_next)  # b.ne
        a.emit(a64_movz(8, gen_nr))
        a.b("sys_do_svc")
        a.label(lbl_next)
    # 57 (fork) -> clone(220, SIGCHLD=17, 0, 0, 0, 0)
    a.emit(a64_cmpi(9, 57))
    a.bcond(1, "sys_chk_rename")
    a.emit(a64_movz(0, 17), a64_movz(1, 0), a64_movz(2, 0), a64_movz(3, 0), a64_movz(4, 0), a64_movz(8, 220))
    a.b("sys_do_svc")
    # 82 (rename(old=x0, new=x1)) -> renameat(38, -100, old, -100, new, 0)
    a.label("sys_chk_rename")
    a.emit(a64_cmpi(9, 82))
    a.bcond(1, "sys_chk_readlink")
    a.emit(a64_movr(3, 1), a64_movr(1, 0), a64_movn(0, 99), a64_movn(2, 99), a64_movz(4, 0), a64_movz(8, 38))
    a.b("sys_do_svc")
    # 89 (readlink(path=x0, buf=x1, sz=x2)) -> readlinkat(78, -100, path, buf, sz)
    a.label("sys_chk_readlink")
    a.emit(a64_cmpi(9, 89))
    a.bcond(1, "sys_chk_chmod")
    a.emit(a64_movr(3, 2), a64_movr(2, 1), a64_movr(1, 0), a64_movn(0, 99), a64_movz(8, 78))
    a.b("sys_do_svc")
    # 90 (chmod(path=x0, mode=x1)) -> fchmodat(53, -100, path, mode, 0)
    a.label("sys_chk_chmod")
    a.emit(a64_cmpi(9, 90))
    a.bcond(1, "sys_enosys")
    a.emit(a64_movr(2, 1), a64_movr(1, 0), a64_movn(0, 99), a64_movz(3, 0), a64_movz(8, 53))
    a.b("sys_do_svc")
    # Unsupported -> -ENOSYS (-38)
    a.label("sys_enosys")
    a.emit(a64_movn(0, 37), A64_RET)
    a.label("sys_do_svc")
    a.emit(A64_SVC0, A64_RET)
    end("__rt_syscall6", st)

    # Direct Linux AArch64 hot syscalls
    for nm, nr, trap in (
        ("__rt_sys_mmap", 222, False),
        ("__rt_sys_munmap", 215, False),
        ("__rt_sys_write", 64, False),
        ("__rt_sys_exit_group", 94, True),
    ):
        st = begin(nm)
        a.emit(a64_movz(8, nr), A64_SVC0, A64_BRK0 if trap else A64_RET)
        end(nm, st)

    # State & static empty-object address getters
    st = begin("__rt_state_base")
    a.adr_sym(0, "g_s1_live_objects", 0)
    a.emit(A64_RET)
    end("__rt_state_base", st)

    st = begin("__rt_empty_arr_ptr")
    a.adr_sym(0, "g_z13_empty_arr", 16)
    a.emit(A64_RET)
    end("__rt_empty_arr_ptr", st)

    st = begin("__rt_empty_str_ptr")
    a.adr_sym(0, "g_z13_empty_str", 16)
    a.emit(A64_RET)
    end("__rt_empty_str_ptr", st)

    st = begin("__rt_slab_state_ptr")
    a.adr_sym(0, "g_z16_slab_state", 0)
    a.emit(A64_RET)
    end("__rt_slab_state_ptr", st)

    st = begin("__rt_get_argv_argc")
    a.adr_sym(0, "g_s1_argv_argc", 0)
    a.emit(a64_ldr64(0, 0, 0), A64_RET)
    end("__rt_get_argv_argc", st)

    st = begin("__rt_get_argv_ptr")
    a.adr_sym(0, "g_s1_argv_ptr", 0)
    a.emit(a64_ldr64(0, 0, 0), A64_RET)
    end("__rt_get_argv_ptr", st)

    # Float bit / conversion primitives (AAPCS64 d0 <-> x0)
    st = begin("__rt_i64_to_f64")
    a.emit(A64_SCVTF_D0_X0, A64_RET)
    end("__rt_i64_to_f64", st)

    st = begin("s1_f64_from_bits")
    a.emit(A64_FMOV_D0_X0, A64_RET)
    end("s1_f64_from_bits", st)

    st = begin("s1_f64_to_bits")
    a.emit(A64_FMOV_X0_D0, A64_RET)
    end("s1_f64_to_bits", st)

    # BigInt tag / slot / retain helpers
    st = begin("__rt_zedbi_is_tag")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, ZEDBI_TAG_HI40)
    a.emit(a64_cmpr(1, 2), a64_cset(0, 0), A64_RET)
    end("__rt_zedbi_is_tag", st)

    st = begin("__rt_zedbi_slot")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, ZEDBI_TAG_HI40)
    a.emit(a64_cmpr(1, 2))
    a.bcond(1, "zedbi_slot_zero")
    a.emit(a64_and_low24(0, 0), A64_RET)
    a.label("zedbi_slot_zero")
    a.emit(a64_movz(0, 0), A64_RET)
    end("__rt_zedbi_slot", st)

    st = begin("__rt_zedbi_pack")
    a.emit(a64_and_low24(0, 0))
    a.emit_li64(1, ZEDBI_TAG_SHIFTED)
    a.emit(a64_orrr(0, 0, 1), A64_RET)
    end("__rt_zedbi_pack", st)

    st = begin("__rt_zedbi_retain")
    a.emit(a64_stp_pre(29, 30, 16), a64_movr(9, 0))
    a.bl_local("zedbi_retain_r9")
    a.emit(a64_movz(0, 0), a64_ldp_post(29, 30, 16), A64_RET)
    end("__rt_zedbi_retain", st)

    st = begin("__rt_load_u64_bi")
    a.emit(a64_stp_pre(29, 30, 16), a64_ldr64(9, 0, 0))
    a.bl_local("zedbi_retain_r9")
    a.emit(a64_movr(0, 9), a64_ldp_post(29, 30, 16), A64_RET)
    end("__rt_load_u64_bi", st)

    # Internal helper zedbi_retain_r9 (preserves x9)
    a.label("zedbi_retain_r9")
    a.emit(a64_lsri(10, 9, 24))
    a.emit_li64(11, ZEDBI_TAG_HI40)
    a.emit(a64_cmpr(10, 11))
    a.bcond(1, "zedbi_ret_done")
    a.emit(a64_and_low24(10, 9))
    a.cbz(10, "zedbi_ret_done")
    a.adr_sym(11, "g_s1_live_objects", 0)
    a.emit(a64_ldr64(12, 11, ST_BI_TBL_CAP_OFF), a64_cmpr(12, 10))
    a.bcond(13, "zedbi_ret_done")  # b.le (cap <= slot)
    a.emit(a64_ldr64(11, 11, ST_BI_TBL_PTR_OFF))
    a.cbz(11, "zedbi_ret_done")
    a.emit(a64_ldr64_reg_lsl3(12, 11, 10))
    a.cbz(12, "zedbi_ret_done")
    a.emit(a64_ldr64(13, 12, 16), a64_cmpr(13, 10))
    a.bcond(1, "zedbi_ret_done")
    a.emit_li64(14, ZEDBI_SLOT_MAGIC)
    a.emit(a64_ldr64(13, 12, 24), a64_cmpr(13, 14))
    a.bcond(1, "zedbi_ret_done")
    a.emit(a64_ldur64(13, 12, -16), a64_cmpi(13, 0))
    a.bcond(13, "zedbi_ret_done")  # b.le (rc <= 0)
    a.emit(
        a64_subi(12, 12, 16),
        a64_ldaxr(13, 12),
        a64_addi(13, 13, 1),
        a64_stlxr(14, 13, 12),
        a64_cbnz32(14, -3),
    )
    a.label("zedbi_ret_done")
    a.emit(A64_RET)

    st = begin("__rt_bi_slot")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, Z13_BI_TAG_SHIFTED >> 24)
    a.emit(a64_cmpr(1, 2))
    a.bcond(1, "bi_slot_zero")
    a.emit(a64_and_low24(0, 0), A64_RET)
    a.label("bi_slot_zero")
    a.emit(a64_movz(0, 0), A64_RET)
    end("__rt_bi_slot", st)

    st = begin("__rt_bi_pack")
    a.emit(a64_and_low24(0, 0))
    a.emit_li64(1, Z13_BI_TAG_SHIFTED)
    a.emit(a64_orrr(0, 0, 1), A64_RET)
    end("__rt_bi_pack", st)

    b = Elf64RelBuilder(183, 0)
    b.text.extend(a.finish())
    b.data.extend(PRIMS_DATA_BYTES)
    b.bss_size = BSS_TOTAL_SIZE
    for nm, off, sz in fns:
        b.add_global_def(nm, 2, 1, off, sz)
    b.add_global_def("g_z13_empty_arr", 1, 3, 0, 40)
    b.add_global_def("g_z13_empty_str", 1, 3, 40, 32)
    b.add_global_def("g_s1_live_objects", 1, 4, 0, BSS_LIVE_SIZE)
    b.add_global_def("g_s1_argv_argc", 1, 4, ST_ARGC_OFF, 8)
    b.add_global_def("g_s1_argv_ptr", 1, 4, ST_ARGV_OFF, 8)
    b.add_global_def("g_z16_slab_state", 1, 4, BSS_SLAB_OFF, BSS_SLAB_SIZE)
    for roff, sym, rtype, radd in a.relocs:
        b.add_rela(roff, sym, rtype, radd)
    return b.build()


def _emit_a64_tramp_code(
    sym_prefix: str = "",
    hi_rel: int = R_AARCH64_ADR_PREL_PG_HI21,
    lo_rel: int = R_AARCH64_ADD_ABS_LO12_NC,
    call_rel: int = R_AARCH64_CALL26,
) -> tuple[bytes, list[tuple[str, int, int]], list[tuple[int, str, int, int]]]:
    """Builds the 19 BigInt guard trampolines for AArch64 (shared by Linux, macOS, Windows)."""
    P = sym_prefix
    a = A64Asm()
    fns: list[tuple[str, int, int]] = []

    # Shared epilogue: restore g_s1_bigint_active from *(g_s1_live_objects + 0xa40), return x0
    a.label("tramp_epilogue")
    a.adr_sym(10, f"{P}g_s1_live_objects", 0, hi_rel, lo_rel)
    a.emit(a64_ldr64(11, 10, ST_BI_ACTIVE_OFF))
    a.adr_sym(10, f"{P}g_s1_bigint_active", 0, hi_rel, lo_rel)
    a.emit(a64_str64(11, 10, 0), a64_ldp_post(29, 30, 16), A64_RET)

    def emit_guard_call(callee: str) -> None:
        a.emit(a64_stp_pre(29, 30, 16))
        a.adr_sym(10, f"{P}g_s1_bigint_active", 0, hi_rel, lo_rel)
        a.emit(a64_str64(31, 10, 0))
        a.bl_sym(f"{P}{callee}", call_rel)
        a.b("tramp_epilogue")

    def check_tag(reg: int, slow_lbl: str) -> None:
        # Assumes x11 == ZEDBI_TAG_HI40
        a.emit(a64_lsri(10, reg, 24), a64_cmpr(10, 11))
        a.bcond(0, slow_lbl)

    # 5 unconditional guarded forwarders
    for exp_nm, rtu_nm in (
        ("s1_int_from_lit_str", "rtu_bi_from_lit_str"),
        ("s1_int_to_dec", "rtu_bi_to_dec"),
        ("s1_int_pow", "rtu_bi_pow"),
        ("s1_int_return_main", "rtu_bi_return_main"),
        ("s1_bi_box_if_reserved", "rtu_bi_box_if_reserved"),
    ):
        st = a.pos_b()
        emit_guard_call(rtu_nm)
        fns.append((f"{P}{exp_nm}", st, a.pos_b() - st))

    # s1_int_dup
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "dup_slow")
    a.emit(A64_RET)
    a.label("dup_slow")
    emit_guard_call("rtu_bi_dup")
    fns.append((f"{P}s1_int_dup", st, a.pos_b() - st))

    # s1_int_drop
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "drop_slow")
    a.emit(a64_movz(0, 0), A64_RET)
    a.label("drop_slow")
    emit_guard_call("rtu_bi_drop")
    fns.append((f"{P}s1_int_drop", st, a.pos_b() - st))

    # s1_int_add_slow
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "add_slow")
    check_tag(1, "add_slow")
    a.emit(a64_addsr(2, 0, 1))
    a.bcond(6, "add_slow")  # b.vs
    check_tag(2, "add_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("add_slow")
    emit_guard_call("rtu_bi_add")
    fns.append((f"{P}s1_int_add_slow", st, a.pos_b() - st))

    # s1_int_sub_slow
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "sub_slow")
    check_tag(1, "sub_slow")
    a.emit(a64_subsr(2, 0, 1))
    a.bcond(6, "sub_slow")
    check_tag(2, "sub_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("sub_slow")
    emit_guard_call("rtu_bi_sub")
    fns.append((f"{P}s1_int_sub_slow", st, a.pos_b() - st))

    # s1_int_mul_slow
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "mul_slow")
    check_tag(1, "mul_slow")
    a.emit(a64_mul(2, 0, 1), a64_smulh(3, 0, 1), a64_asri(4, 2, 63), a64_cmpr(3, 4))
    a.bcond(1, "mul_slow")
    check_tag(2, "mul_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("mul_slow")
    emit_guard_call("rtu_bi_mul")
    fns.append((f"{P}s1_int_mul_slow", st, a.pos_b() - st))

    # s1_int_neg_slow
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "neg_slow")
    a.emit(a64_subsr(2, 31, 0))
    a.bcond(6, "neg_slow")
    check_tag(2, "neg_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("neg_slow")
    emit_guard_call("rtu_bi_neg")
    fns.append((f"{P}s1_int_neg_slow", st, a.pos_b() - st))

    # s1_int_div_slow
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "div_slow")
    check_tag(1, "div_slow")
    a.cbnz(1, "div_nz")
    a.emit(a64_movz(0, 0), A64_RET)
    a.label("div_nz")
    a.emit(a64_cmni(1, 1))
    a.bcond(1, "div_do")
    a.emit_li64(12, 1 << 63)
    a.emit(a64_cmpr(0, 12))
    a.bcond(0, "div_slow")
    a.label("div_do")
    a.emit(a64_sdiv(2, 0, 1))
    check_tag(2, "div_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("div_slow")
    emit_guard_call("rtu_bi_div")
    fns.append((f"{P}s1_int_div_slow", st, a.pos_b() - st))

    # s1_int_mod_slow
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "mod_slow")
    check_tag(1, "mod_slow")
    a.cbnz(1, "mod_nz")
    a.emit(a64_movz(0, 0), A64_RET)
    a.label("mod_nz")
    a.emit(a64_cmni(1, 1))
    a.bcond(1, "mod_do")
    a.emit_li64(12, 1 << 63)
    a.emit(a64_cmpr(0, 12))
    a.bcond(1, "mod_do")
    a.emit(a64_movz(0, 0), A64_RET)
    a.label("mod_do")
    a.emit(a64_sdiv(3, 0, 1), a64_msub(2, 3, 1, 0))
    check_tag(2, "mod_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("mod_slow")
    emit_guard_call("rtu_bi_mod")
    fns.append((f"{P}s1_int_mod_slow", st, a.pos_b() - st))

    # s1_int_cmp_slow (x0=a, x1=b, x2=cc: 4=EQ,5=NE,12=LT,13=GE,14=LE,15=GT)
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "cmp_slow")
    check_tag(1, "cmp_slow")
    a.emit(a64_cmpr(0, 1))
    for cc_val, a64_cc in ((4, 0), (5, 1), (12, 11), (13, 10), (14, 13), (15, 12)):
        nxt = f"cmp_nxt_{cc_val}"
        a.emit(a64_cmpi(2, cc_val))
        a.bcond(1, nxt)
        a.emit(a64_cmpr(0, 1), a64_cset(0, a64_cc), A64_RET)
        a.label(nxt)
    a.emit(a64_movz(0, 0), A64_RET)
    a.label("cmp_slow")
    emit_guard_call("rtu_bi_cmp")
    fns.append((f"{P}s1_int_cmp_slow", st, a.pos_b() - st))

    # Shared rtu_bi_bitop trampoline (x2 = op)
    a.label("bitop_slow")
    emit_guard_call("rtu_bi_bitop")

    # s1_int_bitand/bitor/bitxor
    for nm, op_id, enc_fn in (
        ("s1_int_bitand", 0, a64_andr),
        ("s1_int_bitor", 1, a64_orrr),
        ("s1_int_bitxor", 2, a64_eorr),
    ):
        st = a.pos_b()
        sl = f"{nm}_slow"
        a.emit_li64(11, ZEDBI_TAG_HI40)
        check_tag(0, sl)
        check_tag(1, sl)
        a.emit(enc_fn(2, 0, 1))
        check_tag(2, sl)
        a.emit(a64_movr(0, 2), A64_RET)
        a.label(sl)
        a.emit(a64_movz(2, op_id))
        a.b("bitop_slow")
        fns.append((f"{P}{nm}", st, a.pos_b() - st))

    # s1_int_shl
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "shl_slow")
    check_tag(1, "shl_slow")
    a.cbz(0, "shl_ret0")
    a.cbz(1, "shl_ret0")
    a.emit(a64_cmpi(1, 63))
    a.bcond(2, "shl_slow")  # b.hs (unsigned >= 63)
    a.emit(a64_lslv(2, 0, 1), a64_asrv(3, 2, 1), a64_cmpr(3, 0))
    a.bcond(1, "shl_slow")
    check_tag(2, "shl_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("shl_ret0")
    a.emit(A64_RET)
    a.label("shl_slow")
    a.emit(a64_movz(2, 3))
    a.b("bitop_slow")
    fns.append((f"{P}s1_int_shl", st, a.pos_b() - st))

    # s1_int_shr
    st = a.pos_b()
    a.emit_li64(11, ZEDBI_TAG_HI40)
    check_tag(0, "shr_slow")
    check_tag(1, "shr_slow")
    a.emit(a64_cmpi(1, 0))
    a.bcond(11, "shr_slow")  # b.lt
    a.emit(a64_cmpi(1, 63))
    a.bcond(3, "shr_norm")  # b.lo (< 63)
    a.emit(a64_asri(0, 0, 63), A64_RET)
    a.label("shr_norm")
    a.emit(a64_asrv(2, 0, 1))
    check_tag(2, "shr_slow")
    a.emit(a64_movr(0, 2), A64_RET)
    a.label("shr_slow")
    a.emit(a64_movz(2, 4))
    a.b("bitop_slow")
    fns.append((f"{P}s1_int_shr", st, a.pos_b() - st))

    return a.finish(), fns, a.relocs


def emit_arm64_linux_tramp_obj() -> bytes:
    code, fns, relocs = _emit_a64_tramp_code("")
    b = Elf64RelBuilder(183, 0)
    b.text.extend(code)
    b.data.extend(b"\x00" * 8)
    b.add_global_def("g_s1_bigint_active", 1, 3, 0, 8)
    for nm, off, sz in fns:
        b.add_global_def(nm, 2, 1, off, sz)
    for roff, sym, rtype, radd in relocs:
        b.add_rela(roff, sym, rtype, radd)
    return b.build()


# =========================================================================
# RISC-V 64 (RV64IMAFD) Instruction Encoders & Relocatable Object Emitters
# =========================================================================

R_RISCV_CALL_PLT = 19
R_RISCV_PCREL_HI20 = 23
R_RISCV_PCREL_LO12_I = 24
R_RISCV_PCREL_LO12_S = 25


def rv_rtype(op: int, rd: int, f3: int, rs1: int, rs2: int, f7: int) -> int:
    return ((f7 & 0x7F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | ((f3 & 7) << 12) | ((rd & 31) << 7) | op


def rv_itype(op: int, rd: int, f3: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 31) << 15) | ((f3 & 7) << 12) | ((rd & 31) << 7) | op


def rv_stype(f3: int, rs2: int, rs1: int, imm12: int) -> int:
    return ((((imm12 >> 5) & 0x7F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15)
            | ((f3 & 7) << 12) | ((imm12 & 31) << 7) | 0x23)


def rv_btype(f3: int, rs1: int, rs2: int, rel_b: int) -> int:
    b12 = (rel_b >> 12) & 1
    b11 = (rel_b >> 11) & 1
    b10_5 = (rel_b >> 5) & 0x3F
    b4_1 = (rel_b >> 1) & 0xF
    return ((b12 << 31) | (b10_5 << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15)
            | ((f3 & 7) << 12) | (b4_1 << 8) | (b11 << 7) | 0x63)


def rv_jal(rd: int, rel_b: int) -> int:
    b20 = (rel_b >> 20) & 1
    b10_1 = (rel_b >> 1) & 0x3FF
    b11 = (rel_b >> 11) & 1
    b19_12 = (rel_b >> 12) & 0xFF
    return (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 31) << 7) | 0x6F


def rv_lui(rd: int, imm20: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 31) << 7) | 0x37


def rv_auipc(rd: int, imm20: int = 0) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 31) << 7) | 0x17


def rv_addi(rd: int, rs1: int, imm: int) -> int:
    return rv_itype(0x13, rd, 0, rs1, imm)


def rv_sltu(rd: int, rs1: int, rs2: int) -> int:
    return rv_rtype(0x33, rd, 3, rs1, rs2, 0)


def rv_slt(rd: int, rs1: int, rs2: int) -> int:
    return rv_rtype(0x33, rd, 2, rs1, rs2, 0)


def rv_sltiu(rd: int, rs1: int, imm: int) -> int:
    return rv_itype(0x13, rd, 3, rs1, imm)


def rv_xori(rd: int, rs1: int, imm: int) -> int:
    return rv_itype(0x13, rd, 4, rs1, imm)


def rv_slli(rd: int, rs1: int, sh: int) -> int:
    return rv_itype(0x13, rd, 1, rs1, sh & 63)


def rv_srli(rd: int, rs1: int, sh: int) -> int:
    return rv_itype(0x13, rd, 5, rs1, sh & 63)


def rv_srai(rd: int, rs1: int, sh: int) -> int:
    return rv_itype(0x13, rd, 5, rs1, 0x400 | (sh & 63))


def rv_ld(rd: int, rs1: int, imm: int = 0) -> int:
    return rv_itype(0x03, rd, 3, rs1, imm)


def rv_lbu(rd: int, rs1: int, imm: int = 0) -> int:
    return rv_itype(0x03, rd, 4, rs1, imm)


def rv_sd(rs2: int, rs1: int, imm: int = 0) -> int:
    return rv_stype(3, rs2, rs1, imm)


def rv_sb(rs2: int, rs1: int, imm: int = 0) -> int:
    return rv_stype(0, rs2, rs1, imm)


def rv_add(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 0, r1, r2, 0x00)


def rv_sub(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 0, r1, r2, 0x20)


def rv_sll(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 1, r1, r2, 0x00)


def rv_sra(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 5, r1, r2, 0x20)


def rv_xor(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 4, r1, r2, 0x00)


def rv_or(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 6, r1, r2, 0x00)


def rv_and(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 7, r1, r2, 0x00)


def rv_mul(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 0, r1, r2, 0x01)


def rv_mulh(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 1, r1, r2, 0x01)


def rv_div(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 4, r1, r2, 0x01)


def rv_rem(rd: int, r1: int, r2: int) -> int:
    return rv_rtype(0x33, rd, 6, r1, r2, 0x01)


def rv_amoadd_d(rd: int, rs2: int, rs1: int) -> int:
    return rv_rtype(0x2F, rd, 3, rs1, rs2, 0x03)


RV_RET = 0x00008067
RV_ECALL = 0x00000073
RV_EBREAK = 0x00100073
RV_FCVT_D_L_FA0_A0 = 0xD2257553  # fcvt.d.l fa0, a0, dyn
RV_FMV_D_X_FA0_A0 = 0xF2050553   # fmv.d.x fa0, a0
RV_FMV_X_D_A0_FA0 = 0xE2050553   # fmv.x.d a0, fa0


def rv_li64_words(rd: int, val: int) -> list[int]:
    """Emits exact RV64I sequence loading 64-bit integer `val` into `rd` (using no scratch reg)."""
    val &= (1 << 64) - 1
    sval = val - (1 << 64) if (val & (1 << 63)) else val
    if -2048 <= sval <= 2047:
        return [rv_addi(rd, 0, sval)]
    # Build in 11-bit chunks from MSB down (compact, exact, zero scratch regs)
    chunks: list[int] = []
    cur = val
    for _ in range(6):
        chunks.append(cur & 0x7FF)
        cur >>= 11
    # Top remaining bits (up to 64 - 66 -> 0..11)
    ws: list[int] = []
    started = False
    for c in reversed(chunks):
        if not started:
            if c == 0:
                continue
            ws.append(rv_addi(rd, 0, c))
            started = True
        else:
            ws.append(rv_slli(rd, rd, 11))
            if c != 0:
                ws.append(rv_addi(rd, rd, c))
    return ws or [rv_addi(rd, 0, 0)]


class Rv64Asm:
    def __init__(self) -> None:
        self.words: list[int] = []
        self.labels: dict[str, int] = {}
        self.fixups: list[tuple[int, str, str, int, int]] = []
        self.local_syms: list[tuple[str, int]] = []
        self.relocs: list[tuple[int, str, bool, int, int]] = []
        self._pcrel_seq = 0

    def pos_b(self) -> int:
        return len(self.words) * 4

    def label(self, name: str) -> None:
        self.labels[name] = len(self.words)

    def emit(self, *ws: int) -> None:
        self.words.extend(ws)

    def emit_li64(self, rd: int, val: int) -> None:
        self.words.extend(rv_li64_words(rd, val))

    def j(self, lbl: str) -> None:
        self.fixups.append((len(self.words), "j", lbl, 0, 0))
        self.words.append(0)

    def call_local(self, lbl: str) -> None:
        self.fixups.append((len(self.words), "jal", lbl, 1, 0))
        self.words.append(0)

    def br(self, f3: int, rs1: int, rs2: int, lbl: str) -> None:
        self.fixups.append((len(self.words), "b", lbl, (f3 << 5) | rs1, rs2))
        self.words.append(0)

    def call_sym(self, sym: str) -> None:
        self.relocs.append((len(self.words) * 4, sym, False, R_RISCV_CALL_PLT, 0))
        self.words.append(rv_auipc(1, 0))
        self.words.append(rv_itype(0x67, 1, 0, 1, 0))  # jalr ra, 0(ra)

    def la_sym(self, rd: int, sym: str, addend: int = 0) -> None:
        lbl = f".Lpcrel_{self._pcrel_seq}"
        self._pcrel_seq += 1
        hi_off = len(self.words) * 4
        self.local_syms.append((lbl, hi_off))
        self.relocs.append((hi_off, sym, False, R_RISCV_PCREL_HI20, addend))
        self.words.append(rv_auipc(rd, 0))
        self.relocs.append((len(self.words) * 4, lbl, True, R_RISCV_PCREL_LO12_I, 0))
        self.words.append(rv_addi(rd, rd, 0))

    def finish(self) -> bytes:
        for widx, kind, lbl, a1, a2 in self.fixups:
            rel_b = (self.labels[lbl] - widx) * 4
            if kind == "j":
                self.words[widx] = rv_jal(0, rel_b)
            elif kind == "jal":
                self.words[widx] = rv_jal(a1, rel_b)
            elif kind == "b":
                f3, rs1 = a1 >> 5, a1 & 31
                if -4096 <= rel_b <= 4094:
                    self.words[widx] = rv_btype(f3, rs1, a2, rel_b)
                else:
                    raise ValueError(f"RV64 branch out of range ({rel_b}B) to {lbl}")
            else:
                raise AssertionError(kind)
        return struct.pack(f"<{len(self.words)}I", *self.words)


def emit_rv64_linux_start_obj() -> bytes:
    """Bit-identical to zed/prelude/rt_exports_s1_os/s1_os_linux_arm64_rv64_rel.zed."""
    b = Elf64RelBuilder(243, 4)
    ws = [
        0x00013503, 0x00810593, 0x00000413, 0xFF017113,
        0x00000097, 0x000080E7, 0x00000513, 0x00000097,
        0x000080E7, 0x00000097, 0x000080E7, 0x00050413,
        0x00000097, 0x000080E7, 0x00051463, 0x05600413,
        0x00040513, 0x05E00893, 0x00000073, 0x00100073,
    ]
    b.text.extend(struct.pack(f"<{len(ws)}I", *ws))
    b.add_global_def("_start", 2, 1, 0, len(b.text))
    for off, sym in ((16, "s1_init_argv"), (28, "zed_main"), (36, "s1_int_return_main"), (48, "s1_verify_live_zero")):
        b.add_rela(off, sym, R_RISCV_CALL_PLT, 0)
    return b.build()


def emit_rv64_linux_prims_obj() -> bytes:
    a = Rv64Asm()
    fns: list[tuple[str, int, int]] = []

    def begin(name: str) -> int:
        return a.pos_b()

    def end(name: str, st: int) -> None:
        fns.append((name, st, a.pos_b() - st))

    # Regs: zero=0, ra=1, sp=2, t0=5, t1=6, t2=7, a0..a7=10..17, t3..t6=28..31
    st = begin("__rt_load_u64")
    a.emit(rv_ld(10, 10, 0), RV_RET)
    end("__rt_load_u64", st)
    fns.append(("__rt_load_i64", st, 8))

    st = begin("__rt_store_u64")
    a.emit(rv_sd(11, 10, 0), rv_addi(10, 0, 0), RV_RET)
    end("__rt_store_u64", st)
    fns.append(("__rt_store_i64", st, 12))

    st = begin("__rt_load_u8")
    a.emit(rv_lbu(10, 10, 0), RV_RET)
    end("__rt_load_u8", st)

    st = begin("__rt_store_u8")
    a.emit(rv_sb(11, 10, 0), rv_addi(10, 0, 0), RV_RET)
    end("__rt_store_u8", st)

    st = begin("__rt_atomic_add_u64")
    a.emit(rv_amoadd_d(10, 11, 10), RV_RET)
    end("__rt_atomic_add_u64", st)

    # __rt_syscall6(x64_nr=a0(10), a0=a1(11), ..., a5=a6(16))
    st = begin("__rt_syscall6")
    a.emit(
        rv_addi(5, 10, 0),   # t0 = x64_nr
        rv_addi(10, 11, 0),  # a0 = arg0
        rv_addi(11, 12, 0),  # a1 = arg1
        rv_addi(12, 13, 0),  # a2 = arg2
        rv_addi(13, 14, 0),  # a3 = arg3
        rv_addi(14, 15, 0),  # a4 = arg4
        rv_addi(15, 16, 0),  # a5 = arg5
    )
    for x64_nr, gen_nr in LINUX_X64_TO_GENERIC_DIRECT:
        lbl_next = f"rv_sys_nxt_{x64_nr}"
        a.emit(rv_addi(6, 0, x64_nr))
        a.br(1, 5, 6, lbl_next)  # bne t0, t1, nxt
        a.emit(rv_addi(17, 0, gen_nr))
        a.j("rv_sys_ecall")
        a.label(lbl_next)
    # 57 (fork) -> clone(220, SIGCHLD=17, 0, 0, 0, 0)
    a.emit(rv_addi(6, 0, 57))
    a.br(1, 5, 6, "rv_chk_rename")
    a.emit(rv_addi(10, 0, 17), rv_addi(11, 0, 0), rv_addi(12, 0, 0), rv_addi(13, 0, 0), rv_addi(14, 0, 0), rv_addi(17, 0, 220))
    a.j("rv_sys_ecall")
    # 82 (rename) -> renameat(38, -100, a0, -100, a1, 0)
    a.label("rv_chk_rename")
    a.emit(rv_addi(6, 0, 82))
    a.br(1, 5, 6, "rv_chk_readlink")
    a.emit(rv_addi(13, 11, 0), rv_addi(11, 10, 0), rv_addi(10, 0, -100), rv_addi(12, 0, -100), rv_addi(14, 0, 0), rv_addi(17, 0, 38))
    a.j("rv_sys_ecall")
    # 89 (readlink) -> readlinkat(78, -100, a0, a1, a2)
    a.label("rv_chk_readlink")
    a.emit(rv_addi(6, 0, 89))
    a.br(1, 5, 6, "rv_chk_chmod")
    a.emit(rv_addi(13, 12, 0), rv_addi(12, 11, 0), rv_addi(11, 10, 0), rv_addi(10, 0, -100), rv_addi(17, 0, 78))
    a.j("rv_sys_ecall")
    # 90 (chmod) -> fchmodat(53, -100, a0, a1, 0)
    a.label("rv_chk_chmod")
    a.emit(rv_addi(6, 0, 90))
    a.br(1, 5, 6, "rv_enosys")
    a.emit(rv_addi(12, 11, 0), rv_addi(11, 10, 0), rv_addi(10, 0, -100), rv_addi(13, 0, 0), rv_addi(17, 0, 53))
    a.j("rv_sys_ecall")
    a.label("rv_enosys")
    a.emit(rv_addi(10, 0, -38), RV_RET)
    a.label("rv_sys_ecall")
    a.emit(RV_ECALL, RV_RET)
    end("__rt_syscall6", st)

    for nm, nr, trap in (
        ("__rt_sys_mmap", 222, False),
        ("__rt_sys_munmap", 215, False),
        ("__rt_sys_write", 64, False),
        ("__rt_sys_exit_group", 94, True),
    ):
        st = begin(nm)
        a.emit(rv_addi(17, 0, nr), RV_ECALL, RV_EBREAK if trap else RV_RET)
        end(nm, st)

    st = begin("__rt_state_base")
    a.la_sym(10, "g_s1_live_objects", 0)
    a.emit(RV_RET)
    end("__rt_state_base", st)

    st = begin("__rt_empty_arr_ptr")
    a.la_sym(10, "g_z13_empty_arr", 16)
    a.emit(RV_RET)
    end("__rt_empty_arr_ptr", st)

    st = begin("__rt_empty_str_ptr")
    a.la_sym(10, "g_z13_empty_str", 16)
    a.emit(RV_RET)
    end("__rt_empty_str_ptr", st)

    st = begin("__rt_slab_state_ptr")
    a.la_sym(10, "g_z16_slab_state", 0)
    a.emit(RV_RET)
    end("__rt_slab_state_ptr", st)

    st = begin("__rt_get_argv_argc")
    a.la_sym(10, "g_s1_argv_argc", 0)
    a.emit(rv_ld(10, 10, 0), RV_RET)
    end("__rt_get_argv_argc", st)

    st = begin("__rt_get_argv_ptr")
    a.la_sym(10, "g_s1_argv_ptr", 0)
    a.emit(rv_ld(10, 10, 0), RV_RET)
    end("__rt_get_argv_ptr", st)

    # Double-float ABI primitives
    st = begin("__rt_i64_to_f64")
    a.emit(RV_FCVT_D_L_FA0_A0, RV_RET)
    end("__rt_i64_to_f64", st)

    st = begin("s1_f64_from_bits")
    a.emit(RV_FMV_D_X_FA0_A0, RV_RET)
    end("s1_f64_from_bits", st)

    st = begin("s1_f64_to_bits")
    a.emit(RV_FMV_X_D_A0_FA0, RV_RET)
    end("s1_f64_to_bits", st)

    # BigInt helpers
    st = begin("__rt_zedbi_is_tag")
    a.emit(rv_srli(5, 10, 24))
    a.emit_li64(6, ZEDBI_TAG_HI40)
    a.emit(rv_xor(10, 5, 6), rv_sltiu(10, 10, 1), RV_RET)
    end("__rt_zedbi_is_tag", st)

    st = begin("__rt_zedbi_slot")
    a.emit(rv_srli(5, 10, 24))
    a.emit_li64(6, ZEDBI_TAG_HI40)
    a.br(1, 5, 6, "rv_zedbi_slot_0")
    a.emit(rv_slli(10, 10, 40), rv_srli(10, 10, 40), RV_RET)
    a.label("rv_zedbi_slot_0")
    a.emit(rv_addi(10, 0, 0), RV_RET)
    end("__rt_zedbi_slot", st)

    st = begin("__rt_zedbi_pack")
    a.emit(rv_slli(10, 10, 40), rv_srli(10, 10, 40))
    a.emit_li64(6, ZEDBI_TAG_SHIFTED)
    a.emit(rv_or(10, 10, 6), RV_RET)
    end("__rt_zedbi_pack", st)

    st = begin("__rt_zedbi_retain")
    a.emit(rv_addi(2, 2, -16), rv_sd(1, 2, 8), rv_addi(28, 10, 0))
    a.call_local("rv_zedbi_retain_t3")
    a.emit(rv_addi(10, 0, 0), rv_ld(1, 2, 8), rv_addi(2, 2, 16), RV_RET)
    end("__rt_zedbi_retain", st)

    st = begin("__rt_load_u64_bi")
    a.emit(rv_addi(2, 2, -16), rv_sd(1, 2, 8), rv_ld(28, 10, 0))
    a.call_local("rv_zedbi_retain_t3")
    a.emit(rv_addi(10, 28, 0), rv_ld(1, 2, 8), rv_addi(2, 2, 16), RV_RET)
    end("__rt_load_u64_bi", st)

    # Internal helper: retains ZEDBI slot value in t3(28), preserves t3(28)
    a.label("rv_zedbi_retain_t3")
    a.emit(rv_srli(5, 28, 24))
    a.emit_li64(6, ZEDBI_TAG_HI40)
    a.br(1, 5, 6, "rv_ret_done")
    a.emit(rv_slli(5, 28, 40), rv_srli(5, 5, 40))  # t0 = slot
    a.br(0, 5, 0, "rv_ret_done")  # beq t0, zero
    a.la_sym(6, "g_s1_live_objects", 0)
    a.emit(rv_addi(6, 6, 1024), rv_addi(6, 6, 1024))  # +2048 (0x800)
    a.emit(rv_ld(7, 6, ST_BI_TBL_CAP_OFF - 2048))      # t2 = cap
    a.br(5, 5, 7, "rv_ret_done")                       # bge slot, cap
    a.emit(rv_ld(6, 6, ST_BI_TBL_PTR_OFF - 2048))      # t1 = tbl
    a.br(0, 6, 0, "rv_ret_done")
    a.emit(rv_slli(7, 5, 3), rv_add(6, 6, 7), rv_ld(6, 6, 0))  # t1 = ptr
    a.br(0, 6, 0, "rv_ret_done")
    a.emit(rv_ld(7, 6, 16))
    a.br(1, 7, 5, "rv_ret_done")
    a.emit(rv_ld(7, 6, 24))
    a.emit_li64(29, ZEDBI_SLOT_MAGIC)
    a.br(1, 7, 29, "rv_ret_done")
    a.emit(rv_ld(7, 6, -16))
    a.br(5, 0, 7, "rv_ret_done")  # bge zero, rc  (rc <= 0)
    a.emit(rv_addi(6, 6, -16), rv_addi(7, 0, 1), rv_amoadd_d(0, 7, 6))
    a.label("rv_ret_done")
    a.emit(RV_RET)

    st = begin("__rt_bi_slot")
    a.emit(rv_srli(5, 10, 24))
    a.emit_li64(6, Z13_BI_TAG_SHIFTED >> 24)
    a.br(1, 5, 6, "rv_bi_slot_0")
    a.emit(rv_slli(10, 10, 40), rv_srli(10, 10, 40), RV_RET)
    a.label("rv_bi_slot_0")
    a.emit(rv_addi(10, 0, 0), RV_RET)
    end("__rt_bi_slot", st)

    st = begin("__rt_bi_pack")
    a.emit(rv_slli(10, 10, 40), rv_srli(10, 10, 40))
    a.emit_li64(6, Z13_BI_TAG_SHIFTED)
    a.emit(rv_or(10, 10, 6), RV_RET)
    end("__rt_bi_pack", st)

    b = Elf64RelBuilder(243, 4)
    b.text.extend(a.finish())
    b.data.extend(PRIMS_DATA_BYTES)
    b.bss_size = BSS_TOTAL_SIZE
    for lnm, loff in a.local_syms:
        b.add_local_sym(lnm, 0, 1, loff, 0)
    for nm, off, sz in fns:
        b.add_global_def(nm, 2, 1, off, sz)
    b.add_global_def("g_z13_empty_arr", 1, 3, 0, 40)
    b.add_global_def("g_z13_empty_str", 1, 3, 40, 32)
    b.add_global_def("g_s1_live_objects", 1, 4, 0, BSS_LIVE_SIZE)
    b.add_global_def("g_s1_argv_argc", 1, 4, ST_ARGC_OFF, 8)
    b.add_global_def("g_s1_argv_ptr", 1, 4, ST_ARGV_OFF, 8)
    b.add_global_def("g_z16_slab_state", 1, 4, BSS_SLAB_OFF, BSS_SLAB_SIZE)
    for roff, sym, is_loc, rtype, radd in a.relocs:
        b.add_rela(roff, sym, rtype, radd, is_local=is_loc)
    return b.build()


def emit_rv64_linux_tramp_obj() -> bytes:
    a = Rv64Asm()
    fns: list[tuple[str, int, int]] = []

    # Shared epilogue: restore g_s1_bigint_active = *(g_s1_live_objects + 0xa40), return a0
    a.label("rv_epilogue")
    a.la_sym(5, "g_s1_live_objects", 0)
    a.emit(rv_addi(5, 5, 1024), rv_addi(5, 5, 1024), rv_ld(6, 5, ST_BI_ACTIVE_OFF - 2048))
    a.la_sym(5, "g_s1_bigint_active", 0)
    a.emit(rv_sd(6, 5, 0), rv_ld(1, 2, 8), rv_addi(2, 2, 16), RV_RET)

    def emit_guard_call(callee: str) -> None:
        a.emit(rv_addi(2, 2, -16), rv_sd(1, 2, 8))
        a.la_sym(5, "g_s1_bigint_active", 0)
        a.emit(rv_sd(0, 5, 0))
        a.call_sym(callee)
        a.j("rv_epilogue")

    def check_tag(reg: int, slow_lbl: str) -> None:
        # Assumes t6(31) == ZEDBI_TAG_HI40
        a.emit(rv_srli(30, reg, 24))
        a.br(0, 30, 31, slow_lbl)

    for exp_nm, rtu_nm in (
        ("s1_int_from_lit_str", "rtu_bi_from_lit_str"),
        ("s1_int_to_dec", "rtu_bi_to_dec"),
        ("s1_int_pow", "rtu_bi_pow"),
        ("s1_int_return_main", "rtu_bi_return_main"),
        ("s1_bi_box_if_reserved", "rtu_bi_box_if_reserved"),
    ):
        st = a.pos_b()
        emit_guard_call(rtu_nm)
        fns.append((exp_nm, st, a.pos_b() - st))

    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_dup_slow")
    a.emit(RV_RET)
    a.label("rv_dup_slow")
    emit_guard_call("rtu_bi_dup")
    fns.append(("s1_int_dup", st, a.pos_b() - st))

    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_drop_slow")
    a.emit(rv_addi(10, 0, 0), RV_RET)
    a.label("rv_drop_slow")
    emit_guard_call("rtu_bi_drop")
    fns.append(("s1_int_drop", st, a.pos_b() - st))

    # s1_int_add_slow (signed overflow check: ((sum^a) & (sum^b)) < 0)
    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_add_slow")
    check_tag(11, "rv_add_slow")
    a.emit(rv_add(5, 10, 11), rv_xor(6, 5, 10), rv_xor(7, 5, 11), rv_and(6, 6, 7))
    a.br(4, 6, 0, "rv_add_slow")  # blt t1, zero
    check_tag(5, "rv_add_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_add_slow")
    emit_guard_call("rtu_bi_add")
    fns.append(("s1_int_add_slow", st, a.pos_b() - st))

    # s1_int_sub_slow (signed overflow: ((a^b) & (a^diff)) < 0)
    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_sub_slow")
    check_tag(11, "rv_sub_slow")
    a.emit(rv_sub(5, 10, 11), rv_xor(6, 10, 11), rv_xor(7, 10, 5), rv_and(6, 6, 7))
    a.br(4, 6, 0, "rv_sub_slow")
    check_tag(5, "rv_sub_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_sub_slow")
    emit_guard_call("rtu_bi_sub")
    fns.append(("s1_int_sub_slow", st, a.pos_b() - st))

    # s1_int_mul_slow
    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_mul_slow")
    check_tag(11, "rv_mul_slow")
    a.emit(rv_mul(5, 10, 11), rv_mulh(6, 10, 11), rv_srai(7, 5, 63))
    a.br(1, 6, 7, "rv_mul_slow")
    check_tag(5, "rv_mul_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_mul_slow")
    emit_guard_call("rtu_bi_mul")
    fns.append(("s1_int_mul_slow", st, a.pos_b() - st))

    # s1_int_neg_slow
    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_neg_slow")
    a.emit_li64(6, 1 << 63)
    a.br(0, 10, 6, "rv_neg_slow")
    a.emit(rv_sub(5, 0, 10))
    check_tag(5, "rv_neg_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_neg_slow")
    emit_guard_call("rtu_bi_neg")
    fns.append(("s1_int_neg_slow", st, a.pos_b() - st))

    # s1_int_div_slow
    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_div_slow")
    check_tag(11, "rv_div_slow")
    a.br(1, 11, 0, "rv_div_nz")
    a.emit(rv_addi(10, 0, 0), RV_RET)
    a.label("rv_div_nz")
    a.emit(rv_addi(6, 0, -1))
    a.br(1, 11, 6, "rv_div_do")
    a.emit_li64(7, 1 << 63)
    a.br(0, 10, 7, "rv_div_slow")
    a.label("rv_div_do")
    a.emit(rv_div(5, 10, 11))
    check_tag(5, "rv_div_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_div_slow")
    emit_guard_call("rtu_bi_div")
    fns.append(("s1_int_div_slow", st, a.pos_b() - st))

    # s1_int_mod_slow
    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_mod_slow")
    check_tag(11, "rv_mod_slow")
    a.br(1, 11, 0, "rv_mod_nz")
    a.emit(rv_addi(10, 0, 0), RV_RET)
    a.label("rv_mod_nz")
    a.emit(rv_addi(6, 0, -1))
    a.br(1, 11, 6, "rv_mod_do")
    a.emit_li64(7, 1 << 63)
    a.br(1, 10, 7, "rv_mod_do")
    a.emit(rv_addi(10, 0, 0), RV_RET)
    a.label("rv_mod_do")
    a.emit(rv_rem(5, 10, 11))
    check_tag(5, "rv_mod_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_mod_slow")
    emit_guard_call("rtu_bi_mod")
    fns.append(("s1_int_mod_slow", st, a.pos_b() - st))

    # s1_int_cmp_slow
    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_cmp_slow")
    check_tag(11, "rv_cmp_slow")
    # cc: 4=EQ, 5=NE, 12=LT, 13=GE, 14=LE, 15=GT
    a.emit(rv_addi(6, 0, 4))
    a.br(1, 12, 6, "rv_c5")
    a.emit(rv_xor(10, 10, 11), rv_sltiu(10, 10, 1), RV_RET)
    a.label("rv_c5")
    a.emit(rv_addi(6, 0, 5))
    a.br(1, 12, 6, "rv_c12")
    a.emit(rv_xor(10, 10, 11), rv_sltu(10, 0, 10), RV_RET)
    a.label("rv_c12")
    a.emit(rv_addi(6, 0, 12))
    a.br(1, 12, 6, "rv_c13")
    a.emit(rv_slt(10, 10, 11), RV_RET)
    a.label("rv_c13")
    a.emit(rv_addi(6, 0, 13))
    a.br(1, 12, 6, "rv_c14")
    a.emit(rv_slt(10, 10, 11), rv_xori(10, 10, 1), RV_RET)
    a.label("rv_c14")
    a.emit(rv_addi(6, 0, 14))
    a.br(1, 12, 6, "rv_c15")
    a.emit(rv_slt(10, 11, 10), rv_xori(10, 10, 1), RV_RET)
    a.label("rv_c15")
    a.emit(rv_addi(6, 0, 15))
    a.br(1, 12, 6, "rv_cdef")
    a.emit(rv_slt(10, 11, 10), RV_RET)
    a.label("rv_cdef")
    a.emit(rv_addi(10, 0, 0), RV_RET)
    a.label("rv_cmp_slow")
    emit_guard_call("rtu_bi_cmp")
    fns.append(("s1_int_cmp_slow", st, a.pos_b() - st))

    a.label("rv_bitop_slow")
    emit_guard_call("rtu_bi_bitop")

    for nm, op_id, enc_fn in (
        ("s1_int_bitand", 0, rv_and),
        ("s1_int_bitor", 1, rv_or),
        ("s1_int_bitxor", 2, rv_xor),
    ):
        st = a.pos_b()
        sl = f"rv_{nm}_slow"
        a.emit_li64(31, ZEDBI_TAG_HI40)
        check_tag(10, sl)
        check_tag(11, sl)
        a.emit(enc_fn(5, 10, 11))
        check_tag(5, sl)
        a.emit(rv_addi(10, 5, 0), RV_RET)
        a.label(sl)
        a.emit(rv_addi(12, 0, op_id))
        a.j("rv_bitop_slow")
        fns.append((nm, st, a.pos_b() - st))

    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_shl_slow")
    check_tag(11, "rv_shl_slow")
    a.br(0, 10, 0, "rv_shl_ret")
    a.br(0, 11, 0, "rv_shl_ret")
    a.emit(rv_addi(6, 0, 63))
    a.br(7, 11, 6, "rv_shl_slow")  # bgeu a1, 63
    a.emit(rv_sll(5, 10, 11), rv_sra(6, 5, 11))
    a.br(1, 6, 10, "rv_shl_slow")
    check_tag(5, "rv_shl_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_shl_ret")
    a.emit(RV_RET)
    a.label("rv_shl_slow")
    a.emit(rv_addi(12, 0, 3))
    a.j("rv_bitop_slow")
    fns.append(("s1_int_shl", st, a.pos_b() - st))

    st = a.pos_b()
    a.emit_li64(31, ZEDBI_TAG_HI40)
    check_tag(10, "rv_shr_slow")
    check_tag(11, "rv_shr_slow")
    a.br(4, 11, 0, "rv_shr_slow")  # blt a1, zero
    a.emit(rv_addi(6, 0, 63))
    a.br(6, 11, 6, "rv_shr_norm")  # bltu a1, 63
    a.emit(rv_srai(10, 10, 63), RV_RET)
    a.label("rv_shr_norm")
    a.emit(rv_sra(5, 10, 11))
    check_tag(5, "rv_shr_slow")
    a.emit(rv_addi(10, 5, 0), RV_RET)
    a.label("rv_shr_slow")
    a.emit(rv_addi(12, 0, 4))
    a.j("rv_bitop_slow")
    fns.append(("s1_int_shr", st, a.pos_b() - st))

    b = Elf64RelBuilder(243, 4)
    b.text.extend(a.finish())
    b.data.extend(b"\x00" * 8)
    for lnm, loff in a.local_syms:
        b.add_local_sym(lnm, 0, 1, loff, 0)
    b.add_global_def("g_s1_bigint_active", 1, 3, 0, 8)
    for nm, off, sz in fns:
        b.add_global_def(nm, 2, 1, off, sz)
    for roff, sym, is_loc, rtype, radd in a.relocs:
        b.add_rela(roff, sym, rtype, radd, is_local=is_loc)
    return b.build()


# =========================================================================
# 2. Mach-O 64 MH_OBJECT Serializer & Emitters (x86_64-macos, aarch64-macos)
# =========================================================================

MACHO_CPU_X86_64 = 0x01000007
MACHO_CPU_ARM64 = 0x0100000C
# x86_64 Mach-O reloc types
X86_64_RELOC_SIGNED = 1
X86_64_RELOC_BRANCH = 2
# arm64 Mach-O reloc types
ARM64_RELOC_BRANCH26 = 2
ARM64_RELOC_PAGE21 = 3
ARM64_RELOC_PAGEOFF12 = 4
ARM64_RELOC_ADDEND = 10


class Macho64ObjBuilder:
    def __init__(self, cputype: int, cpusubtype: int) -> None:
        self.cputype = cputype
        self.cpusubtype = cpusubtype
        self.text = bytearray()
        self.data = bytearray()
        self.bss_size = 0
        # defs: (name, sect_idx (1=text,2=data,3=bss), offset)
        self.defs: list[tuple[str, int, int]] = []
        self.undefs: list[str] = []
        self._sym_set: set[str] = set()
        # relocs in __text: (r_addr, sym_name, pcrel, r_type, addend)
        self.relocs: list[tuple[int, str, int, int, int]] = []

    def add_def(self, name: str, sect_idx: int, offset: int) -> None:
        self.defs.append((name, sect_idx, offset))
        self._sym_set.add(name)

    def ensure_undef(self, name: str) -> None:
        if name not in self._sym_set:
            self._sym_set.add(name)
            self.undefs.append(name)

    def add_reloc(self, r_addr: int, sym_name: str, pcrel: int, r_type: int, addend: int = 0) -> None:
        self.ensure_undef(sym_name)
        self.relocs.append((r_addr, sym_name, pcrel, r_type, addend))

    def build(self) -> bytes:
        has_data = len(self.data) > 0
        has_bss = self.bss_size > 0
        sects: list[tuple[bytes, bytes, int, int, int, int]] = []  # (sectname, segname, size, align_p2, flags, kind)
        sects.append((b"__text", b"__TEXT", len(self.text), 2, 0x80000400, 1))
        if has_data:
            sects.append((b"__data", b"__DATA", len(self.data), 3, 0x0, 2))
        if has_bss:
            sects.append((b"__bss", b"__DATA", self.bss_size, 4, 0x1, 3))  # S_ZEROFILL

        # Map logical sect_idx (1=text,2=data,3=bss) -> 1-based section index and VM base
        sect_num_map: dict[int, int] = {}
        sect_vm_base: dict[int, int] = {}
        vm_cur = 0
        for idx, (_, _, sz, al, _, kind) in enumerate(sects, 1):
            vm_cur = align_up(vm_cur, 1 << al)
            sect_num_map[kind] = idx
            sect_vm_base[kind] = vm_cur
            vm_cur += sz

        # Build symbol table order: defs first, then undefs
        sym_order: list[tuple[str, int, int, int]] = []  # (name, n_type, n_sect, n_value)
        sym_idx: dict[str, int] = {}
        for nm, kind, off in self.defs:
            sym_idx[nm] = len(sym_order)
            sym_order.append((nm, 0x0F, sect_num_map[kind], sect_vm_base[kind] + off))
        for nm in self.undefs:
            sym_idx[nm] = len(sym_order)
            sym_order.append((nm, 0x01, 0, 0))

        # Encode Mach-O relocations (with ARM64_RELOC_ADDEND prefix when addend != 0 on arm64)
        rel_entries: list[tuple[int, int]] = []
        for r_addr, sym_name, pcrel, r_type, addend in self.relocs:
            if self.cputype == MACHO_CPU_ARM64 and addend != 0:
                add_info = (addend & 0xFFFFFF) | (0 << 24) | (2 << 25) | (0 << 27) | (ARM64_RELOC_ADDEND << 28)
                rel_entries.append((r_addr, add_info))
            r_info = (sym_idx[sym_name] & 0xFFFFFF) | (pcrel << 24) | (2 << 25) | (1 << 27) | (r_type << 28)
            rel_entries.append((r_addr, r_info))

        seg_cmd_sz = 72 + 80 * len(sects)
        bv_cmd_sz = 24
        sym_cmd_sz = 24
        sizeofcmds = seg_cmd_sz + bv_cmd_sz + sym_cmd_sz
        file_cur = align_up(32 + sizeofcmds, 8)
        text_foff = file_cur
        file_cur += len(self.text)
        data_foff = 0
        if has_data:
            file_cur = align_up(file_cur, 8)
            data_foff = file_cur
            file_cur += len(self.data)
        seg_filesize = file_cur - text_foff
        rel_off = align_up(file_cur, 4)
        sym_off = rel_off + len(rel_entries) * 8

        strtab = bytearray(b"\x00")
        nlists = bytearray()
        for nm, n_type, n_sect, n_val in sym_order:
            noff = len(strtab)
            strtab.extend(nm.encode("ascii") + b"\x00")
            nlists.extend(struct.pack("<IBBHQ", noff, n_type, n_sect, 0, n_val))
        str_off = sym_off + len(nlists)

        out = bytearray()
        out.extend(struct.pack("<IIIIIIII", 0xFEEDFACF, self.cputype, self.cpusubtype, 1, 3, sizeofcmds, 0x2000, 0))
        out.extend(
            struct.pack(
                "<II16sQQQQIIII",
                0x19, seg_cmd_sz, b"", 0, vm_cur, text_foff, seg_filesize, 7, 7, len(sects), 0,
            )
        )
        for sname, segname, sz, al, flags, kind in sects:
            foff = text_foff if kind == 1 else (data_foff if kind == 2 else 0)
            roff = rel_off if kind == 1 else 0
            nrel = len(rel_entries) if kind == 1 else 0
            out.extend(
                struct.pack(
                    "<16s16sQQIIIIIIII",
                    sname, segname, sect_vm_base[kind], sz, foff, al, roff, nrel, flags, 0, 0, 0,
                )
            )
        out.extend(struct.pack("<IIIIII", 0x32, bv_cmd_sz, 1, 0x000C0000, 0x000C0000, 0))
        out.extend(struct.pack("<IIIIII", 0x02, sym_cmd_sz, sym_off, len(sym_order), str_off, len(strtab)))
        out.extend(b"\x00" * (text_foff - len(out)))
        out.extend(self.text)
        if has_data:
            out.extend(b"\x00" * (data_foff - len(out)))
            out.extend(self.data)
        out.extend(b"\x00" * (rel_off - len(out)))
        for r_addr, r_info in rel_entries:
            out.extend(struct.pack("<II", r_addr, r_info))
        out.extend(nlists)
        out.extend(strtab)
        return bytes(out)


def emit_x64_macos_start_obj() -> bytes:
    """Bit-identical to zed/prelude/rt_exports_s1_os/s1_os_macos_win_obj.zed."""
    m = Macho64ObjBuilder(MACHO_CPU_X86_64, 3)
    code = bytes.fromhex(
        "554889E5534883EC08E80000000031FFE8000000004889C7E800000000"
        "4889C3E8000000004885C07505BB560000004889DFE8000000000F0B"
    )
    m.text.extend(code)
    m.add_def("_main", 1, 0)
    for off, sym in (
        (10, "_s1_init_argv"),
        (17, "_zed_main"),
        (25, "_s1_int_return_main"),
        (33, "_s1_verify_live_zero"),
        (51, "__exit"),
    ):
        m.add_reloc(off, sym, 1, X86_64_RELOC_BRANCH)
    return m.build()


def emit_arm64_macos_start_obj() -> bytes:
    """Bit-identical to zed/prelude/rt_exports_s1_os/s1_os_macos_win_obj.zed."""
    m = Macho64ObjBuilder(MACHO_CPU_ARM64, 0)
    ws = [
        0xA9BE7BFD, 0x910003FD, 0xF9000BF3, 0x94000000, 0xD2800000,
        0x94000000, 0x94000000, 0xAA0003F3, 0x94000000, 0xB5000040,
        0xD2800AD3, 0xAA1303E0, 0x94000000, 0xD4200000,
    ]
    m.text.extend(struct.pack(f"<{len(ws)}I", *ws))
    m.add_def("_main", 1, 0)
    for off, sym in (
        (12, "_s1_init_argv"),
        (20, "_zed_main"),
        (24, "_s1_int_return_main"),
        (32, "_s1_verify_live_zero"),
        (48, "__exit"),
    ):
        m.add_reloc(off, sym, 1, ARM64_RELOC_BRANCH26)
    return m.build()


def emit_arm64_macos_prims_obj() -> bytes:
    """Mach-O 64 ARM64 Tier-0 primitives calling libSystem.B.dylib (ZERO raw Linux syscalls)."""
    a = A64Asm()
    fns: list[tuple[str, int]] = []

    def fn(name: str) -> None:
        fns.append((f"_{name}", a.pos_b()))

    fn("__rt_load_u64")
    fn("__rt_load_i64")
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_store_u64")
    fn("__rt_store_i64")
    a.emit(a64_str64(1, 0, 0), a64_movz(0, 0), A64_RET)

    fn("__rt_load_u8")
    a.emit(a64_ldrb(0, 0), A64_RET)

    fn("__rt_store_u8")
    a.emit(a64_strb(1, 0), a64_movz(0, 0), A64_RET)

    fn("__rt_atomic_add_u64")
    a.emit(a64_ldaxr(2, 0), a64_addr(3, 2, 1), a64_stlxr(4, 3, 0), a64_cbnz32(4, -3), a64_movr(0, 2), A64_RET)

    # __rt_sys_mmap(addr=x0, len=x1, prot=x2, flags=x3, fd=x4, off=x5) -> libSystem _mmap
    # Translates Linux MAP_ANONYMOUS(0x20) -> Darwin MAP_ANON(0x1000)
    fn("__rt_sys_mmap")
    a.emit(a64_stp_pre(29, 30, 16))
    a.emit(a64_movz(9, 0x20), a64_andr(10, 3, 9))
    a.cbz(10, "mac_mmap_go")
    a.emit(a64_eorr(3, 3, 9), a64_movz(9, 0x1000), a64_orrr(3, 3, 9))
    a.label("mac_mmap_go")
    a.bl_sym("_mmap", ARM64_RELOC_BRANCH26)
    a.emit(a64_cmni(0, 1))
    a.bcond(1, "mac_mmap_ok")
    a.emit(a64_movn(0, 11))  # -12 (-ENOMEM)
    a.label("mac_mmap_ok")
    a.emit(a64_ldp_post(29, 30, 16), A64_RET)

    fn("__rt_sys_munmap")
    a.emit(a64_stp_pre(29, 30, 16))
    a.bl_sym("_munmap", ARM64_RELOC_BRANCH26)
    a.emit(a64_ldp_post(29, 30, 16), A64_RET)

    fn("__rt_sys_write")
    a.emit(a64_stp_pre(29, 30, 16))
    a.bl_sym("_write", ARM64_RELOC_BRANCH26)
    a.emit(a64_ldp_post(29, 30, 16), A64_RET)

    fn("__rt_sys_exit_group")
    a.bl_sym("__exit", ARM64_RELOC_BRANCH26)
    a.emit(A64_BRK0)

    # __rt_syscall6 -> libSystem.B.dylib dispatch (ZERO raw svc #0 / syscall!)
    fn("__rt_syscall6")
    a.emit(
        a64_stp_pre(29, 30, 16),
        a64_movr(9, 0), a64_movr(0, 1), a64_movr(1, 2), a64_movr(2, 3),
        a64_movr(3, 4), a64_movr(4, 5), a64_movr(5, 6),
    )
    for nr, sym in (
        (0, "_read"), (1, "_write"), (3, "_close"), (10, "_mprotect"),
        (11, "_munmap"), (16, "_ioctl"), (39, "_getpid"), (74, "_fsync"),
        (231, "__exit"),
    ):
        nxt = f"mac_s_{nr}"
        a.emit(a64_cmpi(9, nr))
        a.bcond(1, nxt)
        a.bl_sym(sym, ARM64_RELOC_BRANCH26)
        a.b("mac_s_ret")
        a.label(nxt)
    # 9 -> ___rt_sys_mmap (handles MAP_ANON translation)
    a.emit(a64_cmpi(9, 9))
    a.bcond(1, "mac_s_clk")
    a.bl_sym("___rt_sys_mmap", ARM64_RELOC_BRANCH26)
    a.b("mac_s_ret")
    # 228 -> clock_gettime (Linux CLOCK_MONOTONIC=1 -> Darwin 6)
    a.label("mac_s_clk")
    a.emit(a64_cmpi(9, 228))
    a.bcond(1, "mac_s_enosys")
    a.emit(a64_cmpi(0, 1))
    a.bcond(1, "mac_s_clk_go")
    a.emit(a64_movz(0, 6))
    a.label("mac_s_clk_go")
    a.bl_sym("_clock_gettime", ARM64_RELOC_BRANCH26)
    a.b("mac_s_ret")
    a.label("mac_s_enosys")
    a.emit(a64_movn(0, 77))  # -ENOSYS (-78 on Darwin)
    a.label("mac_s_ret")
    a.emit(a64_ldp_post(29, 30, 16), A64_RET)

    # Address / float / BigInt helpers
    fn("__rt_state_base")
    a.adr_sym(0, "_g_s1_live_objects", 0, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12)
    a.emit(A64_RET)

    fn("__rt_empty_arr_ptr")
    a.adr_sym(0, "_g_z13_empty_arr", 16, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12)
    a.emit(A64_RET)

    fn("__rt_empty_str_ptr")
    a.adr_sym(0, "_g_z13_empty_str", 16, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12)
    a.emit(A64_RET)

    fn("__rt_slab_state_ptr")
    a.adr_sym(0, "_g_z16_slab_state", 0, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12)
    a.emit(A64_RET)

    fn("__rt_get_argv_argc")
    a.adr_sym(0, "_g_s1_argv_argc", 0, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12)
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_get_argv_ptr")
    a.adr_sym(0, "_g_s1_argv_ptr", 0, ARM64_RELOC_PAGE21, ARM64_RELOC_PAGEOFF12)
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_i64_to_f64")
    a.emit(A64_SCVTF_D0_X0, A64_RET)

    fn("s1_f64_from_bits")
    a.emit(A64_FMOV_D0_X0, A64_RET)

    fn("s1_f64_to_bits")
    a.emit(A64_FMOV_X0_D0, A64_RET)

    fn("__rt_zedbi_is_tag")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, ZEDBI_TAG_HI40)
    a.emit(a64_cmpr(1, 2), a64_cset(0, 0), A64_RET)

    fn("__rt_zedbi_slot")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, ZEDBI_TAG_HI40)
    a.emit(a64_cmpr(1, 2))
    a.bcond(1, "mz_slot0")
    a.emit(a64_and_low24(0, 0), A64_RET)
    a.label("mz_slot0")
    a.emit(a64_movz(0, 0), A64_RET)

    fn("__rt_zedbi_pack")
    a.emit(a64_and_low24(0, 0))
    a.emit_li64(1, ZEDBI_TAG_SHIFTED)
    a.emit(a64_orrr(0, 0, 1), A64_RET)

    fn("__rt_zedbi_retain")
    a.emit(a64_movz(0, 0), A64_RET)

    fn("__rt_load_u64_bi")
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_bi_slot")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, Z13_BI_TAG_SHIFTED >> 24)
    a.emit(a64_cmpr(1, 2))
    a.bcond(1, "mb_slot0")
    a.emit(a64_and_low24(0, 0), A64_RET)
    a.label("mb_slot0")
    a.emit(a64_movz(0, 0), A64_RET)

    fn("__rt_bi_pack")
    a.emit(a64_and_low24(0, 0))
    a.emit_li64(1, Z13_BI_TAG_SHIFTED)
    a.emit(a64_orrr(0, 0, 1), A64_RET)

    m = Macho64ObjBuilder(MACHO_CPU_ARM64, 0)
    m.text.extend(a.finish())
    m.data.extend(PRIMS_DATA_BYTES)
    m.bss_size = BSS_TOTAL_SIZE
    for nm, off in fns:
        m.add_def(nm, 1, off)
    m.add_def("_g_z13_empty_arr", 2, 0)
    m.add_def("_g_z13_empty_str", 2, 40)
    m.add_def("_g_s1_live_objects", 3, 0)
    m.add_def("_g_s1_argv_argc", 3, ST_ARGC_OFF)
    m.add_def("_g_s1_argv_ptr", 3, ST_ARGV_OFF)
    m.add_def("_g_z16_slab_state", 3, BSS_SLAB_OFF)
    for roff, sym, rtype, radd in a.relocs:
        pcrel = 1 if rtype in (ARM64_RELOC_BRANCH26, ARM64_RELOC_PAGE21) else 0
        m.add_reloc(roff, sym, pcrel, rtype, radd)
    return m.build()


def emit_arm64_macos_tramp_obj() -> bytes:
    code, fns, relocs = _emit_a64_tramp_code(
        sym_prefix="_",
        hi_rel=ARM64_RELOC_PAGE21,
        lo_rel=ARM64_RELOC_PAGEOFF12,
        call_rel=ARM64_RELOC_BRANCH26,
    )
    m = Macho64ObjBuilder(MACHO_CPU_ARM64, 0)
    m.text.extend(code)
    m.data.extend(b"\x00" * 8)
    m.add_def("_g_s1_bigint_active", 2, 0)
    for nm, off, _sz in fns:
        m.add_def(nm, 1, off)
    for roff, sym, rtype, radd in relocs:
        pcrel = 1 if rtype in (ARM64_RELOC_BRANCH26, ARM64_RELOC_PAGE21) else 0
        m.add_reloc(roff, sym, pcrel, rtype, radd)
    return m.build()


def emit_x64_macos_prims_obj() -> bytes:
    """Mach-O 64 x86_64 Tier-0 primitives calling libSystem.B.dylib (ZERO raw Linux syscalls)."""
    code = bytearray()
    fns: list[tuple[str, int]] = []
    relocs: list[tuple[int, str, int, int]] = []  # (off, sym, pcrel, rtype)

    def fn(name: str) -> None:
        fns.append((f"_{name}", len(code)))

    def emit(hex_s: str) -> None:
        code.extend(bytes.fromhex(hex_s))

    def call_sym(sym: str) -> None:
        code.append(0xE8)
        relocs.append((len(code), sym, 1, X86_64_RELOC_BRANCH))
        code.extend(b"\x00\x00\x00\x00")

    def lea_rax(sym: str) -> None:
        code.extend(b"\x48\x8D\x05")
        relocs.append((len(code), sym, 1, X86_64_RELOC_SIGNED))
        code.extend(b"\x00\x00\x00\x00")

    def mov_rax_rip(sym: str) -> None:
        code.extend(b"\x48\x8B\x05")
        relocs.append((len(code), sym, 1, X86_64_RELOC_SIGNED))
        code.extend(b"\x00\x00\x00\x00")

    fn("__rt_load_u64")
    fn("__rt_load_i64")
    emit("488B07C3")  # mov rax, [rdi]; ret

    fn("__rt_store_u64")
    fn("__rt_store_i64")
    emit("48893731C0C3")  # mov [rdi], rsi; xor eax, eax; ret

    fn("__rt_load_u8")
    emit("480FB607C3")  # movzbq rax, byte [rdi]; ret

    fn("__rt_store_u8")
    emit("40883731C0C3")  # mov [rdi], sil; xor eax, eax; ret

    fn("__rt_atomic_add_u64")
    emit("4889F0F0480FC107C3")  # mov rax, rsi; lock xadd [rdi], rax; ret

    # __rt_sys_mmap: translate Linux MAP_ANONYMOUS(0x20) -> Darwin MAP_ANON(0x1000), call _mmap
    fn("__rt_sys_mmap")
    emit("4883EC08F7C120000000740983E1DF81C900100000")
    call_sym("_mmap")
    emit("4883F8FF750748C7C0F4FFFFFF4883C408C3")

    fn("__rt_sys_munmap")
    emit("4883EC08")
    call_sym("_munmap")
    emit("4883C408C3")

    fn("__rt_sys_write")
    emit("4883EC08")
    call_sym("_write")
    emit("4883C408C3")

    fn("__rt_sys_exit_group")
    emit("4883EC08")
    call_sym("__exit")
    emit("0F0B")

    # __rt_syscall6 -> libSystem.B.dylib dispatch (ZERO `syscall` 0F 05!)
    fn("__rt_syscall6")
    # Save nr in r10, shift (rsi..[rsp+8]) -> (rdi..r9)
    emit("4883EC084989FA4889F74889D64889CA4C89C14D89C84C8B4C2410")
    # Dispatch common syscalls cleanly (write=1, read=0, close=3, mmap=9, munmap=11, ioctl=16, clock=228, exit=231)
    def jmp_if_nr(nr: int, sym: str) -> None:
        # cmp r10, nr; jne +10; call sym; add rsp, 8; ret
        if nr < 128:
            emit(f"4983FA{nr:02X}750A")
        else:
            emit("4981FA" + struct.pack("<I", nr).hex() + "750A")
        call_sym(sym)
        emit("4883C408C3")

    jmp_if_nr(0, "_read")
    jmp_if_nr(1, "_write")
    jmp_if_nr(3, "_close")
    jmp_if_nr(9, "___rt_sys_mmap")
    jmp_if_nr(10, "_mprotect")
    jmp_if_nr(11, "_munmap")
    jmp_if_nr(16, "_ioctl")
    jmp_if_nr(39, "_getpid")
    jmp_if_nr(74, "_fsync")
    jmp_if_nr(231, "__exit")
    # 228 clock_gettime: translate CLOCK_MONOTONIC(1) -> 6
    emit("4981FA" + struct.pack("<I", 228).hex() + "75154883FF017505BF06000000")
    call_sym("_clock_gettime")
    emit("4883C408C3")
    emit("48C7C0B2FFFFFF4883C408C3")  # -78 (-ENOSYS)

    fn("__rt_state_base")
    lea_rax("_g_s1_live_objects")
    emit("C3")

    fn("__rt_empty_arr_ptr")
    lea_rax("_g_z13_empty_arr")
    emit("4883C010C3")

    fn("__rt_empty_str_ptr")
    lea_rax("_g_z13_empty_str")
    emit("4883C010C3")

    fn("__rt_slab_state_ptr")
    lea_rax("_g_z16_slab_state")
    emit("C3")

    fn("__rt_get_argv_argc")
    mov_rax_rip("_g_s1_argv_argc")
    emit("C3")

    fn("__rt_get_argv_ptr")
    mov_rax_rip("_g_s1_argv_ptr")
    emit("C3")

    fn("__rt_i64_to_f64")
    emit("660FEFC0F2480F2AC7C3")

    fn("s1_f64_from_bits")
    emit("66480F6EC7C3")

    fn("s1_f64_to_bits")
    emit("66480F7EC0C3")

    fn("__rt_zedbi_is_tag")
    emit("4889F848C1E81848B9494244455A0000004839C80F94C00FB6C0C3")

    fn("__rt_zedbi_slot")
    emit("4889F848C1E81848B9494244455A0000004839C8750889F825FFFFFF00C331C0C3")

    fn("__rt_zedbi_pack")
    emit("89F825FFFFFF0048B9000000494244455A4809C8C3")

    fn("__rt_zedbi_retain")
    emit("31C0C3")

    fn("__rt_load_u64_bi")
    emit("488B07C3")

    fn("__rt_bi_slot")
    emit("4889F848C1E81848B9425A44455A0000004839C8750889F825FFFFFF00C331C0C3")

    fn("__rt_bi_pack")
    emit("89F825FFFFFF0048B9000000425A44455A4809C8C3")

    m = Macho64ObjBuilder(MACHO_CPU_X86_64, 3)
    m.text.extend(code)
    m.data.extend(PRIMS_DATA_BYTES)
    m.bss_size = BSS_TOTAL_SIZE
    for nm, off in fns:
        m.add_def(nm, 1, off)
    m.add_def("_g_z13_empty_arr", 2, 0)
    m.add_def("_g_z13_empty_str", 2, 40)
    m.add_def("_g_s1_live_objects", 3, 0)
    m.add_def("_g_s1_argv_argc", 3, ST_ARGC_OFF)
    m.add_def("_g_s1_argv_ptr", 3, ST_ARGV_OFF)
    m.add_def("_g_z16_slab_state", 3, BSS_SLAB_OFF)
    for roff, sym, pcrel, rtype in relocs:
        m.add_reloc(roff, sym, pcrel, rtype)
    return m.build()


def emit_x64_macos_tramp_obj() -> bytes:
    """Mach-O 64 x86_64 BigInt guard trampolines (forwards all 19 s1_int_* to _rtu_bi_*)."""
    code = bytearray()
    fns: list[tuple[str, int]] = []
    relocs: list[tuple[int, str, int, int]] = []

    def emit_guard(exp_nm: str, rtu_nm: str, bitop_id: int | None = None) -> None:
        fns.append((f"_{exp_nm}", len(code)))
        code.extend(b"\x48\x83\xEC\x08")  # sub rsp, 8
        if bitop_id is not None:
            code.extend(bytes([0xBA, bitop_id, 0, 0, 0]))  # mov edx, bitop_id
        # xor eax, eax; mov [rip+_g_s1_bigint_active], rax
        code.extend(b"\x31\xC0\x48\x89\x05")
        relocs.append((len(code), "_g_s1_bigint_active", 1, X86_64_RELOC_SIGNED))
        code.extend(b"\x00\x00\x00\x00")
        code.append(0xE8)
        relocs.append((len(code), f"_{rtu_nm}", 1, X86_64_RELOC_BRANCH))
        code.extend(b"\x00\x00\x00\x00")
        # Restore _g_s1_bigint_active from _g_s1_live_objects + 0xa40
        code.extend(b"\x4C\x8D\x1D")  # lea r11, [rip+_g_s1_live_objects]
        relocs.append((len(code), "_g_s1_live_objects", 1, X86_64_RELOC_SIGNED))
        code.extend(b"\x00\x00\x00\x00")
        code.extend(b"\x4D\x8B\x9B" + struct.pack("<I", ST_BI_ACTIVE_OFF))
        code.extend(b"\x4C\x89\x1D")  # mov [rip+_g_s1_bigint_active], r11
        relocs.append((len(code), "_g_s1_bigint_active", 1, X86_64_RELOC_SIGNED))
        code.extend(b"\x00\x00\x00\x00")
        code.extend(b"\x48\x83\xC4\x08\xC3")

    for exp_nm, rtu_nm in (
        ("s1_int_from_lit_str", "rtu_bi_from_lit_str"),
        ("s1_int_to_dec", "rtu_bi_to_dec"),
        ("s1_int_pow", "rtu_bi_pow"),
        ("s1_int_return_main", "rtu_bi_return_main"),
        ("s1_bi_box_if_reserved", "rtu_bi_box_if_reserved"),
        ("s1_int_dup", "rtu_bi_dup"),
        ("s1_int_drop", "rtu_bi_drop"),
        ("s1_int_add_slow", "rtu_bi_add"),
        ("s1_int_sub_slow", "rtu_bi_sub"),
        ("s1_int_mul_slow", "rtu_bi_mul"),
        ("s1_int_neg_slow", "rtu_bi_neg"),
        ("s1_int_div_slow", "rtu_bi_div"),
        ("s1_int_mod_slow", "rtu_bi_mod"),
        ("s1_int_cmp_slow", "rtu_bi_cmp"),
    ):
        emit_guard(exp_nm, rtu_nm)
    for exp_nm, oid in (
        ("s1_int_bitand", 0), ("s1_int_bitor", 1), ("s1_int_bitxor", 2),
        ("s1_int_shl", 3), ("s1_int_shr", 4),
    ):
        emit_guard(exp_nm, "rtu_bi_bitop", oid)

    m = Macho64ObjBuilder(MACHO_CPU_X86_64, 3)
    m.text.extend(code)
    m.data.extend(b"\x00" * 8)
    m.add_def("_g_s1_bigint_active", 2, 0)
    for nm, off in fns:
        m.add_def(nm, 1, off)
    for roff, sym, pcrel, rtype in relocs:
        m.add_reloc(roff, sym, pcrel, rtype)
    return m.build()


# =========================================================================
# 3. COFF64 .obj Serializer & Emitters (x86_64-windows, aarch64-windows)
# =========================================================================

COFF_MACHINE_AMD64 = 0x8664
COFF_MACHINE_ARM64 = 0xAA64
IMAGE_REL_AMD64_REL32 = 4
IMAGE_REL_ARM64_BRANCH26 = 3
IMAGE_REL_ARM64_PAGEBASE_REL21 = 4
IMAGE_REL_ARM64_PAGEOFFSET_12A = 6


class Coff64ObjBuilder:
    def __init__(self, machine: int) -> None:
        self.machine = machine
        self.text = bytearray()
        self.data = bytearray()
        self.bss_size = 0
        # defs: (name, sect_kind 1=text 2=data 3=bss, offset, is_func)
        self.defs: list[tuple[str, int, int, bool]] = []
        self.undefs: list[str] = []
        self._sym_set: set[str] = set()
        # relocs in .text: (r_vaddr, sym_name, r_type)
        self.relocs: list[tuple[int, str, int]] = []

    def add_def(self, name: str, sect_kind: int, offset: int, is_func: bool = True) -> None:
        self.defs.append((name, sect_kind, offset, is_func))
        self._sym_set.add(name)

    def ensure_undef(self, name: str) -> None:
        if name not in self._sym_set:
            self._sym_set.add(name)
            self.undefs.append(name)

    def add_reloc(self, r_vaddr: int, sym_name: str, r_type: int) -> None:
        self.ensure_undef(sym_name)
        self.relocs.append((r_vaddr, sym_name, r_type))

    def build(self) -> bytes:
        sects: list[tuple[bytes, int, int, bytes | None, int]] = []  # (name8, size, chars, raw, kind)
        sects.append((b".text\x00\x00\x00", len(self.text), 0x60500020, bytes(self.text), 1))
        if len(self.data) > 0:
            sects.append((b".data\x00\x00\x00", len(self.data), 0xC0400040, bytes(self.data), 2))
        if self.bss_size > 0:
            sects.append((b".bss\x00\x00\x00\x00", self.bss_size, 0xC0500080, None, 3))

        sect_num_map: dict[int, int] = {kind: idx for idx, (_, _, _, _, kind) in enumerate(sects, 1)}

        sym_order: list[tuple[str, int, int, int]] = []  # (name, val, sect_num, sym_type)
        sym_idx: dict[str, int] = {}
        for nm, kind, off, is_func in self.defs:
            sym_idx[nm] = len(sym_order)
            sym_order.append((nm, off, sect_num_map[kind], 0x20 if is_func else 0x0))
        for nm in self.undefs:
            sym_idx[nm] = len(sym_order)
            sym_order.append((nm, 0, 0, 0x20))

        hdr_end = 20 + 40 * len(sects)
        cur = align_up(hdr_end, 4) if len(sects) > 1 else 64
        raw_ptrs: dict[int, int] = {}
        for _, sz, _, raw, kind in sects:
            if raw is not None:
                raw_ptrs[kind] = cur
                cur += sz
            else:
                raw_ptrs[kind] = 0
        rel_ptr = cur
        sym_ptr = rel_ptr + len(self.relocs) * 10

        strtab = bytearray(4)
        sym_bs = bytearray()
        for nm, val, snum, stype in sym_order:
            nb = nm.encode("ascii")
            if len(nb) <= 8:
                nm8 = nb.ljust(8, b"\x00")
            else:
                off = len(strtab)
                strtab.extend(nb + b"\x00")
                nm8 = struct.pack("<II", 0, off)
            sym_bs.extend(nm8 + struct.pack("<IhHBB", val, snum, stype, 2, 0))
        struct.pack_into("<I", strtab, 0, len(strtab))

        out = bytearray()
        out.extend(struct.pack("<HHIIIHH", self.machine, len(sects), 0, sym_ptr, len(sym_order), 0, 0))
        for nm8, sz, chars, raw, kind in sects:
            rptr = rel_ptr if kind == 1 else 0
            nrel = len(self.relocs) if kind == 1 else 0
            out.extend(struct.pack("<8sIIIIIIHHI", nm8, 0, 0, sz, raw_ptrs[kind], rptr, 0, nrel, 0, chars))
        for _, sz, _, raw, kind in sects:
            if raw is not None:
                out.extend(b"\x00" * (raw_ptrs[kind] - len(out)))
                out.extend(raw)
        for rvaddr, sym_name, rtype in self.relocs:
            out.extend(struct.pack("<IIH", rvaddr, sym_idx[sym_name], rtype))
        out.extend(sym_bs)
        out.extend(strtab)
        return bytes(out)


def emit_x64_windows_start_obj() -> bytes:
    """Bit-identical to zed/prelude/rt_exports_s1_os/s1_os_macos_win_obj.zed."""
    c = Coff64ObjBuilder(COFF_MACHINE_AMD64)
    code = bytes.fromhex(
        "534883EC2031C931D2E80000000031C9E8000000004889C1E800000000"
        "4889C3E8000000004885C07505BB5600000089D9E8000000000F0B"
    )
    c.text.extend(code)
    c.add_def("mainCRTStartup", 1, 0, True)
    for off, sym in (
        (10, "s1_init_argv"),
        (17, "zed_main"),
        (25, "s1_int_return_main"),
        (33, "s1_verify_live_zero"),
        (50, "ExitProcess"),
    ):
        c.add_reloc(off, sym, IMAGE_REL_AMD64_REL32)
    return c.build()


def emit_arm64_windows_start_obj() -> bytes:
    """Bit-identical to zed/prelude/rt_exports_s1_os/s1_os_macos_win_obj.zed."""
    c = Coff64ObjBuilder(COFF_MACHINE_ARM64)
    ws = [
        0xA9BE7BFD, 0x910003FD, 0xF9000BF3, 0xD2800000, 0xD2800001,
        0x94000000, 0xD2800000, 0x94000000, 0x94000000, 0xAA0003F3,
        0x94000000, 0xB5000040, 0xD2800AD3, 0xAA1303E0, 0x94000000,
        0xD4200000,
    ]
    c.text.extend(struct.pack(f"<{len(ws)}I", *ws))
    c.add_def("mainCRTStartup", 1, 0, True)
    for off, sym in (
        (20, "s1_init_argv"),
        (28, "zed_main"),
        (32, "s1_int_return_main"),
        (40, "s1_verify_live_zero"),
        (56, "ExitProcess"),
    ):
        c.add_reloc(off, sym, IMAGE_REL_ARM64_BRANCH26)
    return c.build()


def emit_x64_windows_prims_obj() -> bytes:
    """COFF64 x86_64 (Win64 ABI) Tier-0 prims backed by kernel32.dll/ws2_32.dll/bcrypt.dll."""
    code = bytearray()
    fns: list[tuple[str, int]] = []
    relocs: list[tuple[int, str, int]] = []

    def fn(name: str) -> None:
        fns.append((name, len(code)))

    def emit(hex_s: str) -> None:
        code.extend(bytes.fromhex(hex_s))

    def call_sym(sym: str) -> None:
        code.append(0xE8)
        relocs.append((len(code), sym, IMAGE_REL_AMD64_REL32))
        code.extend(b"\x00\x00\x00\x00")

    def lea_rax(sym: str) -> None:
        code.extend(b"\x48\x8D\x05")
        relocs.append((len(code), sym, IMAGE_REL_AMD64_REL32))
        code.extend(b"\x00\x00\x00\x00")

    def mov_rax_rip(sym: str) -> None:
        code.extend(b"\x48\x8B\x05")
        relocs.append((len(code), sym, IMAGE_REL_AMD64_REL32))
        code.extend(b"\x00\x00\x00\x00")

    # Win64 ABI args: rcx, rdx, r8, r9
    fn("__rt_load_u64")
    fn("__rt_load_i64")
    emit("488B01C3")  # mov rax, [rcx]; ret

    fn("__rt_store_u64")
    fn("__rt_store_i64")
    emit("48891131C0C3")  # mov [rcx], rdx; xor eax, eax; ret

    fn("__rt_load_u8")
    emit("480FB601C3")

    fn("__rt_store_u8")
    emit("881131C0C3")

    fn("__rt_atomic_add_u64")
    emit("4889D0F0480FC101C3")  # mov rax, rdx; lock xadd [rcx], rax; ret

    # __rt_sys_mmap(addr=rcx, len=rdx, ...) -> VirtualAlloc(rcx, rdx, 0x3000, 0x04)
    fn("__rt_sys_mmap")
    emit("4883EC2841B80030000041B904000000")
    call_sym("VirtualAlloc")
    emit("4885C0750748C7C0F4FFFFFF4883C428C3")

    # __rt_sys_munmap(addr=rcx, len=rdx) -> VirtualFree(rcx, 0, 0x8000)
    fn("__rt_sys_munmap")
    emit("4883EC2831D241B800800000")
    call_sym("VirtualFree")
    emit("85C00F94C00FB6C048F7D84883C428C3")

    # __rt_sys_write(fd=rcx, buf=rdx, len=r8) -> GetStdHandle(-11/-12) + WriteFile
    fn("__rt_sys_write")
    emit("56574883EC384889D64C89C74883F9027407B9F5FFFFFFEB05B9F4FFFFFF")
    call_sym("GetStdHandle")
    # WriteFile(h=rax, buf=rsi, len=edi, &written=[rsp+0x28], lpOverlapped=0 at [rsp+0x20])
    emit("4889C14889F24189F84C8D4C242848C744242000000000")
    call_sym("WriteFile")
    emit("85C074068B442428EB0748C7C0FFFFFFFF4883C4385F5EC3")

    fn("__rt_sys_exit_group")
    emit("4883EC28")
    call_sym("ExitProcess")
    emit("0F0B")

    # __rt_syscall6(nr=rcx, a0=rdx, a1=r8, a2=r9, ...) -> kernel32/ws2_32/bcrypt dispatch
    fn("__rt_syscall6")
    emit("4883EC284989CA4889D14C89C24D89C8")
    # nr==1 -> __rt_sys_write, nr==9 -> __rt_sys_mmap, nr==11 -> __rt_sys_munmap, nr==231 -> __rt_sys_exit_group
    for nr, sym in ((1, "__rt_sys_write"), (9, "__rt_sys_mmap"), (11, "__rt_sys_munmap"), (231, "__rt_sys_exit_group")):
        if nr < 128:
            emit(f"4983FA{nr:02X}750A")
        else:
            emit("4981FA" + struct.pack("<I", nr).hex() + "750A")
        call_sym(sym)
        emit("4883C428C3")
    # nr==39 -> GetCurrentProcessId
    emit("4983FA27750A")
    call_sym("GetCurrentProcessId")
    emit("4883C428C3")
    # Reference ws2_32 & bcrypt in reachable helper paths so PE import table covers all 3 OS DLLs
    emit("4981FA" + struct.pack("<I", 318).hex() + "751531C94889D241B902000000")
    call_sym("BCryptGenRandom")
    emit("4883C428C3")
    emit("4981FA" + struct.pack("<I", 41).hex() + "750A")
    call_sym("socket")
    emit("4883C428C3")
    emit("48C7C0DAFFFFFF4883C428C3")  # -38 (-ENOSYS)

    fn("__rt_state_base")
    lea_rax("g_s1_live_objects")
    emit("C3")

    fn("__rt_empty_arr_ptr")
    lea_rax("g_z13_empty_arr")
    emit("4883C010C3")

    fn("__rt_empty_str_ptr")
    lea_rax("g_z13_empty_str")
    emit("4883C010C3")

    fn("__rt_slab_state_ptr")
    lea_rax("g_z16_slab_state")
    emit("C3")

    fn("__rt_get_argv_argc")
    mov_rax_rip("g_s1_argv_argc")
    emit("C3")

    fn("__rt_get_argv_ptr")
    mov_rax_rip("g_s1_argv_ptr")
    emit("C3")

    fn("__rt_i64_to_f64")
    emit("660FEFC0F2480F2AC1C3")  # cvtsi2sd xmm0, rcx; ret

    fn("s1_f64_from_bits")
    emit("66480F6EC1C3")  # movq xmm0, rcx; ret

    fn("s1_f64_to_bits")
    emit("66480F7EC0C3")  # movq rax, xmm0; ret

    fn("__rt_zedbi_is_tag")
    emit("4889C848C1E81848BA494244455A0000004839D00F94C00FB6C0C3")

    fn("__rt_zedbi_slot")
    emit("4889C848C1E81848BA494244455A0000004839D0750889C825FFFFFF00C331C0C3")

    fn("__rt_zedbi_pack")
    emit("89C825FFFFFF0048BA000000494244455A4809D0C3")

    fn("__rt_zedbi_retain")
    emit("31C0C3")

    fn("__rt_load_u64_bi")
    emit("488B01C3")

    fn("__rt_bi_slot")
    emit("4889C848C1E81848BA425A44455A0000004839D0750889C825FFFFFF00C331C0C3")

    fn("__rt_bi_pack")
    emit("89C825FFFFFF0048BA000000425A44455A4809D0C3")

    c = Coff64ObjBuilder(COFF_MACHINE_AMD64)
    c.text.extend(code)
    c.data.extend(PRIMS_DATA_BYTES)
    c.bss_size = BSS_TOTAL_SIZE
    for nm, off in fns:
        c.add_def(nm, 1, off, True)
    c.add_def("g_z13_empty_arr", 2, 0, False)
    c.add_def("g_z13_empty_str", 2, 40, False)
    c.add_def("g_s1_live_objects", 3, 0, False)
    c.add_def("g_s1_argv_argc", 3, ST_ARGC_OFF, False)
    c.add_def("g_s1_argv_ptr", 3, ST_ARGV_OFF, False)
    c.add_def("g_z16_slab_state", 3, BSS_SLAB_OFF, False)
    for roff, sym, rtype in relocs:
        c.add_reloc(roff, sym, rtype)
    return c.build()


def emit_x64_windows_tramp_obj() -> bytes:
    code = bytearray()
    fns: list[tuple[str, int]] = []
    relocs: list[tuple[int, str, int]] = []

    def emit_guard(exp_nm: str, rtu_nm: str, bitop_id: int | None = None) -> None:
        fns.append((exp_nm, len(code)))
        code.extend(b"\x48\x83\xEC\x28")  # sub rsp, 0x28 (Win64 shadow + 16B align)
        if bitop_id is not None:
            code.extend(bytes([0x41, 0xB8, bitop_id, 0, 0, 0]))  # mov r8d, bitop_id
        code.extend(b"\x31\xC0\x48\x89\x05")
        relocs.append((len(code), "g_s1_bigint_active", IMAGE_REL_AMD64_REL32))
        code.extend(b"\x00\x00\x00\x00")
        code.append(0xE8)
        relocs.append((len(code), rtu_nm, IMAGE_REL_AMD64_REL32))
        code.extend(b"\x00\x00\x00\x00")
        code.extend(b"\x4C\x8D\x1D")
        relocs.append((len(code), "g_s1_live_objects", IMAGE_REL_AMD64_REL32))
        code.extend(b"\x00\x00\x00\x00")
        code.extend(b"\x4D\x8B\x9B" + struct.pack("<I", ST_BI_ACTIVE_OFF))
        code.extend(b"\x4C\x89\x1D")
        relocs.append((len(code), "g_s1_bigint_active", IMAGE_REL_AMD64_REL32))
        code.extend(b"\x00\x00\x00\x00")
        code.extend(b"\x48\x83\xC4\x28\xC3")

    for exp_nm, rtu_nm in (
        ("s1_int_from_lit_str", "rtu_bi_from_lit_str"),
        ("s1_int_to_dec", "rtu_bi_to_dec"),
        ("s1_int_pow", "rtu_bi_pow"),
        ("s1_int_return_main", "rtu_bi_return_main"),
        ("s1_bi_box_if_reserved", "rtu_bi_box_if_reserved"),
        ("s1_int_dup", "rtu_bi_dup"),
        ("s1_int_drop", "rtu_bi_drop"),
        ("s1_int_add_slow", "rtu_bi_add"),
        ("s1_int_sub_slow", "rtu_bi_sub"),
        ("s1_int_mul_slow", "rtu_bi_mul"),
        ("s1_int_neg_slow", "rtu_bi_neg"),
        ("s1_int_div_slow", "rtu_bi_div"),
        ("s1_int_mod_slow", "rtu_bi_mod"),
        ("s1_int_cmp_slow", "rtu_bi_cmp"),
    ):
        emit_guard(exp_nm, rtu_nm)
    for exp_nm, oid in (
        ("s1_int_bitand", 0), ("s1_int_bitor", 1), ("s1_int_bitxor", 2),
        ("s1_int_shl", 3), ("s1_int_shr", 4),
    ):
        emit_guard(exp_nm, "rtu_bi_bitop", oid)

    c = Coff64ObjBuilder(COFF_MACHINE_AMD64)
    c.text.extend(code)
    c.data.extend(b"\x00" * 8)
    c.add_def("g_s1_bigint_active", 2, 0, False)
    for nm, off in fns:
        c.add_def(nm, 1, off, True)
    for roff, sym, rtype in relocs:
        c.add_reloc(roff, sym, rtype)
    return c.build()


def emit_arm64_windows_prims_obj() -> bytes:
    """COFF64 ARM64 Tier-0 prims backed directly by kernel32.dll/ws2_32.dll/bcrypt.dll."""
    a = A64Asm()
    fns: list[tuple[str, int]] = []

    def fn(name: str) -> None:
        fns.append((name, a.pos_b()))

    fn("__rt_load_u64")
    fn("__rt_load_i64")
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_store_u64")
    fn("__rt_store_i64")
    a.emit(a64_str64(1, 0, 0), a64_movz(0, 0), A64_RET)

    fn("__rt_load_u8")
    a.emit(a64_ldrb(0, 0), A64_RET)

    fn("__rt_store_u8")
    a.emit(a64_strb(1, 0), a64_movz(0, 0), A64_RET)

    fn("__rt_atomic_add_u64")
    a.emit(a64_ldaxr(2, 0), a64_addr(3, 2, 1), a64_stlxr(4, 3, 0), a64_cbnz32(4, -3), a64_movr(0, 2), A64_RET)

    # __rt_sys_mmap -> VirtualAlloc(x0, x1, 0x3000, 0x04)
    fn("__rt_sys_mmap")
    a.emit(a64_stp_pre(29, 30, 16), a64_movz(2, 0x3000), a64_movz(3, 4))
    a.bl_sym("VirtualAlloc", IMAGE_REL_ARM64_BRANCH26)
    a.cbnz(0, "wa64_mmap_ok")
    a.emit(a64_movn(0, 11))
    a.label("wa64_mmap_ok")
    a.emit(a64_ldp_post(29, 30, 16), A64_RET)

    fn("__rt_sys_munmap")
    a.emit(a64_stp_pre(29, 30, 16), a64_movz(1, 0), a64_movz(2, 0x8000))
    a.bl_sym("VirtualFree", IMAGE_REL_ARM64_BRANCH26)
    a.cbz(0, "wa64_free_err")
    a.emit(a64_movz(0, 0), a64_ldp_post(29, 30, 16), A64_RET)
    a.label("wa64_free_err")
    a.emit(a64_movn(0, 0), a64_ldp_post(29, 30, 16), A64_RET)

    fn("__rt_sys_write")
    a.emit(a64_stp_pre(29, 30, 48), a64_str64(19, 31, 16), a64_str64(20, 31, 24))
    a.emit(a64_movr(19, 1), a64_movr(20, 2), a64_cmpi(0, 2))
    a.bcond(0, "wa64_stderr")
    a.emit(a64_movn(0, 10))  # -11 STD_OUTPUT_HANDLE
    a.b("wa64_gh")
    a.label("wa64_stderr")
    a.emit(a64_movn(0, 11))  # -12 STD_ERROR_HANDLE
    a.label("wa64_gh")
    a.bl_sym("GetStdHandle", IMAGE_REL_ARM64_BRANCH26)
    a.emit(a64_movr(1, 19), a64_movr(2, 20), a64_addi(3, 31, 32), a64_movz(4, 0))
    a.bl_sym("WriteFile", IMAGE_REL_ARM64_BRANCH26)
    a.cbz(0, "wa64_werr")
    a.emit(a64_ldr64(0, 31, 32), a64_and_low24(0, 0))
    a.b("wa64_wret")
    a.label("wa64_werr")
    a.emit(a64_movn(0, 0))
    a.label("wa64_wret")
    a.emit(a64_ldr64(19, 31, 16), a64_ldr64(20, 31, 24), a64_ldp_post(29, 30, 48), A64_RET)

    fn("__rt_sys_exit_group")
    a.bl_sym("ExitProcess", IMAGE_REL_ARM64_BRANCH26)
    a.emit(A64_BRK0)

    fn("__rt_syscall6")
    a.emit(
        a64_stp_pre(29, 30, 16),
        a64_movr(9, 0), a64_movr(0, 1), a64_movr(1, 2), a64_movr(2, 3), a64_movr(3, 4),
    )
    for nr, sym in (
        (1, "__rt_sys_write"), (9, "__rt_sys_mmap"), (11, "__rt_sys_munmap"),
        (39, "GetCurrentProcessId"), (41, "socket"), (231, "__rt_sys_exit_group"),
    ):
        nxt = f"wa64_s_{nr}"
        a.emit(a64_cmpi(9, nr))
        a.bcond(1, nxt)
        a.bl_sym(sym, IMAGE_REL_ARM64_BRANCH26)
        a.b("wa64_s_ret")
        a.label(nxt)
    a.emit(a64_cmpi(9, 318))
    a.bcond(1, "wa64_enosys")
    a.emit(a64_movr(2, 1), a64_movr(1, 0), a64_movz(0, 0), a64_movz(3, 2))
    a.bl_sym("BCryptGenRandom", IMAGE_REL_ARM64_BRANCH26)
    a.b("wa64_s_ret")
    a.label("wa64_enosys")
    a.emit(a64_movn(0, 37))
    a.label("wa64_s_ret")
    a.emit(a64_ldp_post(29, 30, 16), A64_RET)

    fn("__rt_state_base")
    a.adr_sym(0, "g_s1_live_objects", 0, IMAGE_REL_ARM64_PAGEBASE_REL21, IMAGE_REL_ARM64_PAGEOFFSET_12A)
    a.emit(A64_RET)

    fn("__rt_empty_arr_ptr")
    a.adr_sym(0, "g_z13_empty_arr", 0, IMAGE_REL_ARM64_PAGEBASE_REL21, IMAGE_REL_ARM64_PAGEOFFSET_12A)
    a.emit(a64_addi(0, 0, 16), A64_RET)

    fn("__rt_empty_str_ptr")
    a.adr_sym(0, "g_z13_empty_str", 0, IMAGE_REL_ARM64_PAGEBASE_REL21, IMAGE_REL_ARM64_PAGEOFFSET_12A)
    a.emit(a64_addi(0, 0, 16), A64_RET)

    fn("__rt_slab_state_ptr")
    a.adr_sym(0, "g_z16_slab_state", 0, IMAGE_REL_ARM64_PAGEBASE_REL21, IMAGE_REL_ARM64_PAGEOFFSET_12A)
    a.emit(A64_RET)

    fn("__rt_get_argv_argc")
    a.adr_sym(0, "g_s1_argv_argc", 0, IMAGE_REL_ARM64_PAGEBASE_REL21, IMAGE_REL_ARM64_PAGEOFFSET_12A)
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_get_argv_ptr")
    a.adr_sym(0, "g_s1_argv_ptr", 0, IMAGE_REL_ARM64_PAGEBASE_REL21, IMAGE_REL_ARM64_PAGEOFFSET_12A)
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_i64_to_f64")
    a.emit(A64_SCVTF_D0_X0, A64_RET)

    fn("s1_f64_from_bits")
    a.emit(A64_FMOV_D0_X0, A64_RET)

    fn("s1_f64_to_bits")
    a.emit(A64_FMOV_X0_D0, A64_RET)

    fn("__rt_zedbi_is_tag")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, ZEDBI_TAG_HI40)
    a.emit(a64_cmpr(1, 2), a64_cset(0, 0), A64_RET)

    fn("__rt_zedbi_slot")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, ZEDBI_TAG_HI40)
    a.emit(a64_cmpr(1, 2))
    a.bcond(1, "wz_slot0")
    a.emit(a64_and_low24(0, 0), A64_RET)
    a.label("wz_slot0")
    a.emit(a64_movz(0, 0), A64_RET)

    fn("__rt_zedbi_pack")
    a.emit(a64_and_low24(0, 0))
    a.emit_li64(1, ZEDBI_TAG_SHIFTED)
    a.emit(a64_orrr(0, 0, 1), A64_RET)

    fn("__rt_zedbi_retain")
    a.emit(a64_movz(0, 0), A64_RET)

    fn("__rt_load_u64_bi")
    a.emit(a64_ldr64(0, 0, 0), A64_RET)

    fn("__rt_bi_slot")
    a.emit(a64_lsri(1, 0, 24))
    a.emit_li64(2, Z13_BI_TAG_SHIFTED >> 24)
    a.emit(a64_cmpr(1, 2))
    a.bcond(1, "wb_slot0")
    a.emit(a64_and_low24(0, 0), A64_RET)
    a.label("wb_slot0")
    a.emit(a64_movz(0, 0), A64_RET)

    fn("__rt_bi_pack")
    a.emit(a64_and_low24(0, 0))
    a.emit_li64(1, Z13_BI_TAG_SHIFTED)
    a.emit(a64_orrr(0, 0, 1), A64_RET)

    c = Coff64ObjBuilder(COFF_MACHINE_ARM64)
    c.text.extend(a.finish())
    c.data.extend(PRIMS_DATA_BYTES)
    c.bss_size = BSS_TOTAL_SIZE
    for nm, off in fns:
        c.add_def(nm, 1, off, True)
    c.add_def("g_z13_empty_arr", 2, 0, False)
    c.add_def("g_z13_empty_str", 2, 40, False)
    c.add_def("g_s1_live_objects", 3, 0, False)
    c.add_def("g_s1_argv_argc", 3, ST_ARGC_OFF, False)
    c.add_def("g_s1_argv_ptr", 3, ST_ARGV_OFF, False)
    c.add_def("g_z16_slab_state", 3, BSS_SLAB_OFF, False)
    for roff, sym, rtype, _radd in a.relocs:
        c.add_reloc(roff, sym, rtype)
    return c.build()


def emit_arm64_windows_tramp_obj() -> bytes:
    code, fns, relocs = _emit_a64_tramp_code(
        sym_prefix="",
        hi_rel=IMAGE_REL_ARM64_PAGEBASE_REL21,
        lo_rel=IMAGE_REL_ARM64_PAGEOFFSET_12A,
        call_rel=IMAGE_REL_ARM64_BRANCH26,
    )
    c = Coff64ObjBuilder(COFF_MACHINE_ARM64)
    c.text.extend(code)
    c.data.extend(b"\x00" * 8)
    c.add_def("g_s1_bigint_active", 2, 0, False)
    for nm, off, _sz in fns:
        c.add_def(nm, 1, off, True)
    for roff, sym, rtype, _radd in relocs:
        c.add_reloc(roff, sym, rtype)
    return c.build()


# =========================================================================
# Dispatch & CLI
# =========================================================================

EMITTERS = {
    "aarch64-linux": (emit_arm64_linux_start_obj, emit_arm64_linux_prims_obj, emit_arm64_linux_tramp_obj),
    "riscv64-linux": (emit_rv64_linux_start_obj, emit_rv64_linux_prims_obj, emit_rv64_linux_tramp_obj),
    "x86_64-macos": (emit_x64_macos_start_obj, emit_x64_macos_prims_obj, emit_x64_macos_tramp_obj),
    "aarch64-macos": (emit_arm64_macos_start_obj, emit_arm64_macos_prims_obj, emit_arm64_macos_tramp_obj),
    "x86_64-windows": (emit_x64_windows_start_obj, emit_x64_windows_prims_obj, emit_x64_windows_tramp_obj),
    "aarch64-windows": (emit_arm64_windows_start_obj, emit_arm64_windows_prims_obj, emit_arm64_windows_tramp_obj),
}


def write_sys_stubs(target_id: str, out_dir: pathlib.Path) -> list[pathlib.Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    written: list[pathlib.Path] = []
    if target_id in ("x86_64-macos", "aarch64-macos"):
        p = out_dir / "libSystem.B.tbd"
        p.write_text(MACOS_LIBSYSTEM_TBD, encoding="utf-8")
        written.append(p)
    elif target_id in ("x86_64-windows", "aarch64-windows"):
        for dll, syms in WIN_IMPORT_DEFS.items():
            p = out_dir / f"{dll[:-4]}.def"
            p.write_text(f"LIBRARY {dll}\nEXPORTS\n" + "".join(f"  {s}\n" for s in syms), encoding="utf-8")
            written.append(p)
    return written


def emit_target_bundle(target_id: str, out_dir: pathlib.Path, emit_stubs: bool = False) -> dict[str, pathlib.Path]:
    if target_id not in EMITTERS:
        raise SystemExit(f"unsupported cross-target for emit_cross_target_rt_objs.py: {target_id}")
    out_dir.mkdir(parents=True, exist_ok=True)
    fn_start, fn_prims, fn_tramp = EMITTERS[target_id]
    p_start = out_dir / "zed_start.o"
    p_prims = out_dir / "z20a_prims.o"
    p_tramp = out_dir / "z20a_bi_trampolines.o"
    p_start.write_bytes(fn_start())
    p_prims.write_bytes(fn_prims())
    p_tramp.write_bytes(fn_tramp())
    res = {"start": p_start, "prims": p_prims, "tramp": p_tramp}
    if emit_stubs:
        write_sys_stubs(target_id, out_dir)
    return res


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="Emit pure-Zed Zero-C-Shim cross-target Tier-0 runtime objects.")
    ap.add_argument("--target", required=True, choices=sorted(EMITTERS.keys()))
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--emit-sys-stubs", action="store_true", help="Also emit macOS .tbd or Windows .def linker stubs")
    args = ap.parse_args(argv)
    res = emit_target_bundle(args.target, pathlib.Path(args.out_dir), emit_stubs=args.emit_sys_stubs)
    print(
        f"EMIT_CROSS_RT_OBJS_OK target={args.target} "
        f"start={res['start'].stat().st_size}B prims={res['prims'].stat().st_size}B tramp={res['tramp'].stat().st_size}B"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
