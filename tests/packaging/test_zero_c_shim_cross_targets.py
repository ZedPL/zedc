#!/usr/bin/env python3
"""Packaging & Cross-Target Zero-C-Shim Verification Suite (`agy60k`).

Proves all 6 non-`x86_64-linux` native targets work cleanly with `--zero-c-shim`:
  - `aarch64-linux`   (ELF64 ET_REL / EXEC, EM_AARCH64=183, svc #0, asm-generic syscall xlat)
  - `riscv64-linux`   (ELF64 ET_REL / EXEC, EM_RISCV=243, e_flags=4 double-ABI, ecall)
  - `x86_64-macos`    (Mach-O 64 MH_OBJECT / MH_EXECUTE, CPU_TYPE_X86_64, libSystem.B.dylib + CS_ADHOC JIT)
  - `aarch64-macos`   (Mach-O 64 MH_OBJECT / MH_EXECUTE, CPU_TYPE_ARM64,  libSystem.B.dylib + CS_ADHOC JIT)
  - `x86_64-windows`  (COFF64 / PE32+, 0x8664, mainCRTStartup, kernel32/ws2_32/bcrypt, 0 CRT)
  - `aarch64-windows` (COFF64 / PE32+, 0xAA64, mainCRTStartup, kernel32/ws2_32/bcrypt, 0 CRT)

Run directly (`python3 tests/packaging/test_zero_c_shim_cross_targets.py`) or via `pytest`.
"""

from __future__ import annotations

import os
import re
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
RELEASE_SH = REPO_ROOT / "scripts/build_pure_zed_release.sh"
TEST_SUITES_SH = REPO_ROOT / "scripts/check_all_test_suites.sh"
EMITTER_PY = REPO_ROOT / "scripts/emit_cross_target_rt_objs.py"
OS_SPEC_ZED = REPO_ROOT / "zed/prelude/rt_exports_s1_os/s1_os_cross_target_spec.zed"

if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

import emit_cross_target_rt_objs as emitter  # noqa: E402

SIX_CROSS_TARGETS: tuple[str, ...] = (
    "aarch64-linux",
    "riscv64-linux",
    "x86_64-macos",
    "aarch64-macos",
    "x86_64-windows",
    "aarch64-windows",
)

POISON_CC_BINS: tuple[str, ...] = (
    "cc",
    "gcc",
    "clang",
    "c++",
    "g++",
    "clang++",
    "tcc",
    "cl.exe",
    "zig",
    "aarch64-linux-gnu-gcc",
    "riscv64-linux-gnu-gcc",
)

REQUIRED_TIER0_SYMS: tuple[str, ...] = (
    "__rt_load_u64",
    "__rt_load_i64",
    "__rt_store_u64",
    "__rt_store_i64",
    "__rt_load_u8",
    "__rt_store_u8",
    "__rt_atomic_add_u64",
    "__rt_syscall6",
    "__rt_sys_mmap",
    "__rt_sys_munmap",
    "__rt_sys_write",
    "__rt_sys_exit_group",
    "__rt_state_base",
    "__rt_empty_arr_ptr",
    "__rt_empty_str_ptr",
    "__rt_slab_state_ptr",
    "__rt_get_argv_argc",
    "__rt_get_argv_ptr",
    "__rt_i64_to_f64",
    "s1_f64_from_bits",
    "s1_f64_to_bits",
    "__rt_zedbi_is_tag",
    "__rt_zedbi_slot",
    "__rt_zedbi_pack",
    "__rt_zedbi_retain",
    "__rt_load_u64_bi",
    "__rt_bi_slot",
    "__rt_bi_pack",
    "g_s1_live_objects",
    "g_s1_argv_argc",
    "g_s1_argv_ptr",
    "g_z13_empty_arr",
    "g_z13_empty_str",
    "g_z16_slab_state",
    "g_s1_bigint_active",
    "s1_int_add_slow",
    "s1_int_sub_slow",
    "s1_int_mul_slow",
    "s1_int_div_slow",
    "s1_int_mod_slow",
    "s1_int_neg_slow",
    "s1_int_cmp_slow",
    "s1_int_bitand",
    "s1_int_bitor",
    "s1_int_bitxor",
    "s1_int_shl",
    "s1_int_shr",
    "s1_int_dup",
    "s1_int_drop",
    "s1_int_from_lit_str",
    "s1_int_to_dec",
    "s1_int_pow",
    "s1_int_return_main",
    "s1_bi_box_if_reserved",
)

FORBIDDEN_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "__libc_start_main",
    "glibc",
    "msvcrt",
    "ucrtbase",
    "vcruntime",
    "api-ms-win-crt",
)

REAL_CROSS_ZED_SRC = """PortCaps = [];

main() -> int {
    mp0: int ->? int = Map();
    mp1 = mp0.set(1, 20).set(2, 22);
    st0: Set(int) = Set();
    st1 = st0.insert(7).insert(9).remove(7);
    xs = [1, 2, 3].push(4);
    p70 = 2 ^ 70;
    s70 = "${p70}";
    msum = (mp1.get(1) else #notFound -> 0) + (mp1[2] else #notFound -> 0);
    ok = msum == 42 && st1.len == 1 && st1.contains(9) && xs.len == 4 && s70 == "1180591620717411303424";
    _w = writeStdout("AGY60K_CROSS_ZERO_SHIM_OK\\n");
    if ok { 0 } else { 11 }
}
"""


def make_poison_cc_env(work_dir: Path) -> tuple[dict[str, str], Path]:
    """Build a PATH where any C compiler invocation logs a violation and fails loudly (rc=99)."""
    poison_dir = work_dir / "poison_cc_bin"
    poison_dir.mkdir(parents=True, exist_ok=True)
    hit_log = work_dir / "poison_cc_hits.log"
    for name in POISON_CC_BINS:
        shim = poison_dir / name
        shim.write_text(
            f"#!/usr/bin/env bash\n"
            f'printf "%s %s\\n" "{name}" "$*" >> "{hit_log}"\n'
            f'echo "FORBIDDEN C COMPILER INVOCATION: {name} $*" >&2\n'
            f"exit 99\n",
            encoding="utf-8",
        )
        shim.chmod(0o755)
    env = dict(os.environ)
    env["PATH"] = f"{poison_dir}:{env.get('PATH', '')}"
    env.pop("CC", None)
    env.pop("CXX", None)
    return env, hit_log


def assert_zero_cc_hits(hit_log: Path, context: str) -> None:
    if hit_log.exists() and hit_log.read_text(encoding="utf-8").strip():
        raise AssertionError(
            f"C compiler was invoked during [{context}]:\n{hit_log.read_text(encoding='utf-8')}"
        )


def run_cmd(
    cmd: list[str],
    *,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    if check and proc.returncode != 0:
        raise AssertionError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def assert_fails_closed(
    label: str,
    cmd: list[str],
    *,
    env: dict[str, str] | None = None,
    expect_substr: str | None = None,
) -> None:
    proc = run_cmd(cmd, env=env, check=False)
    assert proc.returncode != 0, (
        f"[{label}] unexpectedly succeeded:\ncmd: {' '.join(cmd)}\n"
        f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
    )
    combined = (proc.stdout + "\n" + proc.stderr).lower()
    if expect_substr:
        assert expect_substr.lower() in combined, (
            f"[{label}] missing expected substring {expect_substr!r} in:\n{combined}"
        )


def pick_tool(*names: str) -> str:
    for n in names:
        p = shutil.which(n)
        if p:
            return p
    raise RuntimeError(f"missing required binutils/llvm tool (tried {names})")


def nm_defined_syms(path: Path) -> set[str]:
    nm_bin = pick_tool("llvm-nm", "nm")
    out = run_cmd([nm_bin, "-g", "--defined-only", str(path)]).stdout
    return {
        parts[2]
        for line in out.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W", "S"}
    }


def nm_undef_syms(path: Path) -> set[str]:
    nm_bin = pick_tool("llvm-nm", "nm")
    out = run_cmd([nm_bin, "-u", str(path)]).stdout
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            syms.add(parts[1])
        elif len(parts) == 1 and parts[0] != "U" and not parts[0].endswith(":"):
            syms.add(parts[0])
    return syms


def parse_macos_tbd_symbols(tbd_text: str) -> set[str]:
    m = re.search(r"symbols:\s*\[(.*?)\]", tbd_text, re.S)
    assert m, "failed to parse symbols from MACOS_LIBSYSTEM_TBD"
    return {tok.strip() for tok in m.group(1).split(",") if tok.strip()}


def audit_start_obj_bytes(target_id: str, start_o: Path) -> None:
    raw = start_o.read_bytes()
    if target_id == "aarch64-linux":
        assert raw[:4] == b"\x7fELF" and raw[4] == 2 and raw[5] == 1
        e_type, e_mach = struct.unpack_from("<HH", raw, 16)
        e_flags = struct.unpack_from("<I", raw, 48)[0]
        assert e_type == 1 and e_mach == 183 and e_flags == 0
        assert b"\x00_start\x00" in raw and b".note.GNU-stack\x00" in raw
        # mov x8, #94 (SYS_exit_group); svc #0; mov x19, #86 (leak code)
        assert bytes([0xC8, 0x0B, 0x80, 0xD2, 0x01, 0x00, 0x00, 0xD4]) in raw
        assert bytes([0xD3, 0x0A, 0x80, 0xD2]) in raw
        assert "_start" in nm_defined_syms(start_o)
        assert nm_undef_syms(start_o) == {
            "s1_init_argv",
            "zed_main",
            "s1_int_return_main",
            "s1_verify_live_zero",
        }
    elif target_id == "riscv64-linux":
        assert raw[:4] == b"\x7fELF" and raw[4] == 2 and raw[5] == 1
        e_type, e_mach = struct.unpack_from("<HH", raw, 16)
        e_flags = struct.unpack_from("<I", raw, 48)[0]
        assert e_type == 1 and e_mach == 243 and e_flags == 4
        assert b"\x00_start\x00" in raw and b".note.GNU-stack\x00" in raw
        # addi a7, zero, 94 (SYS_exit_group); ecall; addi s0, zero, 86 (leak code)
        assert bytes([0x93, 0x08, 0xE0, 0x05, 0x73, 0x00, 0x00, 0x00]) in raw
        assert bytes([0x13, 0x04, 0x60, 0x05]) in raw
        assert "_start" in nm_defined_syms(start_o)
        assert nm_undef_syms(start_o) == {
            "s1_init_argv",
            "zed_main",
            "s1_int_return_main",
            "s1_verify_live_zero",
        }
    elif target_id in ("x86_64-macos", "aarch64-macos"):
        magic, cputype, _sub, filetype, ncmds = struct.unpack_from("<IIIII", raw, 0)
        want_cpu = 0x01000007 if target_id == "x86_64-macos" else 0x0100000C
        assert magic == 0xFEEDFACF and cputype == want_cpu and filetype == 1 and ncmds == 3
        assert b"\x00_main\x00" in raw and b"\x00__exit\x00" in raw
        # ZERO raw Linux syscall opcodes in macOS startup object
        assert b"\x0f\x05" not in raw
        assert b"\x01\x00\x00\xd4" not in raw
        assert "_main" in nm_defined_syms(start_o)
        assert nm_undef_syms(start_o) == {
            "_s1_init_argv",
            "_zed_main",
            "_s1_int_return_main",
            "_s1_verify_live_zero",
            "__exit",
        }
    elif target_id in ("x86_64-windows", "aarch64-windows"):
        machine, nsect, _ts, _sp, nsym = struct.unpack_from("<HHIII", raw, 0)
        want_m = 0x8664 if target_id == "x86_64-windows" else 0xAA64
        assert machine == want_m and nsect == 1 and nsym == 6
        assert b"mainCRTStartup\x00" in raw and b"ExitProcess\x00" in raw
        low = raw.lower()
        for bad in (b"msvcrt", b"ucrtbase", b"vcruntime", b"libcmt", b"rt_shim"):
            assert bad not in low, f"{target_id} zed_start.o contains forbidden {bad!r}"
        assert "mainCRTStartup" in nm_defined_syms(start_o)
        assert nm_undef_syms(start_o) == {
            "s1_init_argv",
            "zed_main",
            "s1_int_return_main",
            "s1_verify_live_zero",
            "ExitProcess",
        }
    else:
        raise AssertionError(target_id)


def audit_os_syscall_and_api_tables(target_id: str, work_dir: Path) -> None:
    """Verify OS syscall translation / libSystem.B.dylib / Win32 API tables directly on z20a_prims.o."""
    tdir = work_dir / f"tables_{target_id}"
    res = emitter.emit_target_bundle(target_id, tdir, emit_stubs=True)
    prims_o = res["prims"]
    raw_prims = prims_o.read_bytes()
    undefs = nm_undef_syms(prims_o)

    if target_id in ("aarch64-linux", "riscv64-linux"):
        # Direct Linux asm-generic syscall table: zero external OS symbols needed!
        assert undefs == set(), f"{target_id} z20a_prims.o has unexpected undefs: {sorted(undefs)}"
        # Verify 1:1 parity with pure-Zed s1_os_cross_target_spec.zed (whitespace-normalized)
        spec_txt = re.sub(r"\s+", " ", OS_SPEC_ZED.read_text(encoding="utf-8"))
        assert len(emitter.LINUX_X64_TO_GENERIC_DIRECT) == 24
        for x64_nr, gen_nr in emitter.LINUX_X64_TO_GENERIC_DIRECT:
            pat = f"x64_nr == {x64_nr}"
            assert pat in spec_txt, f"missing {pat} in {OS_SPEC_ZED}"
            assert f"generic_nr: {gen_nr}," in spec_txt, f"missing generic_nr {gen_nr} in {OS_SPEC_ZED}"
        for x64_nr, gen_nr, remap in (
            (57, 220, "XLAT_FORK_TO_CLONE"),
            (82, 38, "XLAT_RENAME_TO_RENAMEAT"),
            (89, 78, "XLAT_READLINK_TO_READLINKAT"),
            (90, 53, "XLAT_CHMOD_TO_FCHMODAT"),
        ):
            assert f"generic_nr: {gen_nr}, remap_kind: {remap}" in spec_txt
        # Verify trap instruction exists in disassembled __rt_syscall6
        objdump_bin = pick_tool("llvm-objdump", "objdump")
        dis = run_cmd([objdump_bin, "-d", str(prims_o)]).stdout
        if target_id == "aarch64-linux":
            assert "svc\t#0" in dis or "svc #0" in dis, f"{target_id}: missing svc #0 in z20a_prims.o"
        else:
            assert "ecall" in dis, f"{target_id}: missing ecall in z20a_prims.o"
    elif target_id in ("x86_64-macos", "aarch64-macos"):
        tbd_path = tdir / "libSystem.B.tbd"
        assert tbd_path.is_file()
        tbd_txt = tbd_path.read_text(encoding="utf-8")
        assert "/usr/lib/libSystem.B.dylib" in tbd_txt
        tbd_syms = parse_macos_tbd_symbols(tbd_txt)
        for req in ("__exit", "_mmap", "_munmap", "_write", "_read", "_clock_gettime", "_ioctl"):
            assert req in tbd_syms, f"{target_id} libSystem.B.tbd missing {req}"
        bad_undefs = sorted(s for s in undefs if s not in tbd_syms)
        assert not bad_undefs, f"{target_id} z20a_prims.o undefs outside libSystem.B.tbd: {bad_undefs}"
        # Ensure ZERO raw Linux syscall instructions inside Mach-O __text section
        # Extract __text bounds from LC_SEGMENT_64 -> section_64 #0
        sect_size, sect_off = struct.unpack_from("<QI", raw_prims, 32 + 72 + 40)
        text_bytes = raw_prims[sect_off : sect_off + sect_size]
        assert b"\x0f\x05" not in text_bytes, f"{target_id}: forbidden Linux syscall (0f 05) in __text"
        assert b"\x01\x00\x00\xd4" not in text_bytes, f"{target_id}: forbidden Linux svc #0 in __text"
    elif target_id in ("x86_64-windows", "aarch64-windows"):
        allowed_win: set[str] = set()
        for dll, syms in emitter.WIN_IMPORT_DEFS.items():
            def_p = tdir / f"{dll[:-4]}.def"
            assert def_p.is_file(), f"missing {def_p}"
            def_txt = def_p.read_text(encoding="utf-8")
            assert f"LIBRARY {dll}" in def_txt
            for s in syms:
                assert s in def_txt
                allowed_win.add(s)
        for req in ("ExitProcess", "VirtualAlloc", "VirtualFree", "WriteFile", "GetStdHandle", "BCryptGenRandom"):
            assert req in allowed_win
        bad_undefs = sorted(s for s in undefs if s not in allowed_win)
        assert not bad_undefs, f"{target_id} z20a_prims.o undefs outside Win32 defs: {bad_undefs}"
        low = raw_prims.lower()
        for bad in (b"msvcrt", b"ucrtbase", b"vcruntime", b"api-ms-win-crt"):
            assert bad not in low


def build_minimal_user_stub_obj(target_id: str, out_o: Path) -> None:
    """Emit a tiny C-compiler-free object defining zed_main + 3 Tier-0 entry hooks and calling prims."""
    if target_id == "aarch64-linux":
        a = emitter.A64Asm()
        fns: list[tuple[str, int, int]] = []
        # s1_init_argv: ret
        st = a.pos_b()
        a.emit(emitter.A64_RET)
        fns.append(("s1_init_argv", st, a.pos_b() - st))
        # zed_main: call __rt_state_base, return 0
        st = a.pos_b()
        a.emit(emitter.a64_stp_pre(29, 30, 16))
        a.bl_sym("__rt_state_base")
        a.emit(emitter.a64_movz(0, 0), emitter.a64_ldp_post(29, 30, 16), emitter.A64_RET)
        fns.append(("zed_main", st, a.pos_b() - st))
        # s1_int_return_main: ret (x0 passthrough)
        st = a.pos_b()
        a.emit(emitter.A64_RET)
        fns.append(("s1_int_return_main", st, a.pos_b() - st))
        # s1_verify_live_zero: mov x0, #1; ret
        st = a.pos_b()
        a.emit(emitter.a64_movz(0, 1), emitter.A64_RET)
        fns.append(("s1_verify_live_zero", st, a.pos_b() - st))
        b = emitter.Elf64RelBuilder(183, 0)
        b.text.extend(a.finish())
        for nm, off, sz in fns:
            b.add_global_def(nm, 2, 1, off, sz)
        for roff, sym, rtype, radd in a.relocs:
            b.add_rela(roff, sym, rtype, radd)
        out_o.write_bytes(b.build())
    elif target_id == "riscv64-linux":
        a = emitter.Rv64Asm()
        fns = []
        st = a.pos_b()
        a.emit(emitter.RV_RET)
        fns.append(("s1_init_argv", st, a.pos_b() - st))
        st = a.pos_b()
        a.emit(emitter.rv_addi(2, 2, -16), emitter.rv_sd(1, 2, 8))
        a.call_sym("__rt_state_base")
        a.emit(emitter.rv_addi(10, 0, 0), emitter.rv_ld(1, 2, 8), emitter.rv_addi(2, 2, 16), emitter.RV_RET)
        fns.append(("zed_main", st, a.pos_b() - st))
        st = a.pos_b()
        a.emit(emitter.RV_RET)
        fns.append(("s1_int_return_main", st, a.pos_b() - st))
        st = a.pos_b()
        a.emit(emitter.rv_addi(10, 0, 1), emitter.RV_RET)
        fns.append(("s1_verify_live_zero", st, a.pos_b() - st))
        b = emitter.Elf64RelBuilder(243, 4)
        b.text.extend(a.finish())
        for nm, off, sz in fns:
            b.add_global_def(nm, 2, 1, off, sz)
        for roff, sym, is_loc, rtype, radd in a.relocs:
            b.add_rela(roff, sym, rtype, radd, is_local=is_loc)
        out_o.write_bytes(b.build())
    elif target_id == "x86_64-macos":
        m = emitter.Macho64ObjBuilder(emitter.MACHO_CPU_X86_64, 3)
        # _s1_init_argv: ret
        m.add_def("_s1_init_argv", 1, len(m.text))
        m.text.extend(b"\xC3")
        # _zed_main: sub rsp, 8; call ___rt_state_base; xor eax, eax; add rsp, 8; ret
        m.add_def("_zed_main", 1, len(m.text))
        m.text.extend(b"\x48\x83\xEC\x08\xE8")
        m.add_reloc(len(m.text), "___rt_state_base", 1, emitter.X86_64_RELOC_BRANCH)
        m.text.extend(b"\x00\x00\x00\x00\x31\xC0\x48\x83\xC4\x08\xC3")
        # _s1_int_return_main: mov rax, rdi; ret
        m.add_def("_s1_int_return_main", 1, len(m.text))
        m.text.extend(b"\x48\x89\xF8\xC3")
        # _s1_verify_live_zero: mov eax, 1; ret
        m.add_def("_s1_verify_live_zero", 1, len(m.text))
        m.text.extend(b"\xB8\x01\x00\x00\x00\xC3")
        out_o.write_bytes(m.build())
    elif target_id == "aarch64-macos":
        a = emitter.A64Asm()
        m = emitter.Macho64ObjBuilder(emitter.MACHO_CPU_ARM64, 0)
        m.add_def("_s1_init_argv", 1, a.pos_b())
        a.emit(emitter.A64_RET)
        m.add_def("_zed_main", 1, a.pos_b())
        a.emit(emitter.a64_stp_pre(29, 30, 16))
        a.bl_sym("___rt_state_base", emitter.ARM64_RELOC_BRANCH26)
        a.emit(emitter.a64_movz(0, 0), emitter.a64_ldp_post(29, 30, 16), emitter.A64_RET)
        m.add_def("_s1_int_return_main", 1, a.pos_b())
        a.emit(emitter.A64_RET)
        m.add_def("_s1_verify_live_zero", 1, a.pos_b())
        a.emit(emitter.a64_movz(0, 1), emitter.A64_RET)
        m.text.extend(a.finish())
        for roff, sym, rtype, _radd in a.relocs:
            m.add_reloc(roff, sym, 1, rtype)
        out_o.write_bytes(m.build())
    elif target_id == "x86_64-windows":
        c = emitter.Coff64ObjBuilder(emitter.COFF_MACHINE_AMD64)
        c.add_def("s1_init_argv", 1, len(c.text), True)
        c.text.extend(b"\xC3")
        c.add_def("zed_main", 1, len(c.text), True)
        c.text.extend(b"\x48\x83\xEC\x28\xE8")
        c.add_reloc(len(c.text), "__rt_state_base", emitter.IMAGE_REL_AMD64_REL32)
        c.text.extend(b"\x00\x00\x00\x00\x31\xC0\x48\x83\xC4\x28\xC3")
        c.add_def("s1_int_return_main", 1, len(c.text), True)
        c.text.extend(b"\x48\x89\xC8\xC3")
        c.add_def("s1_verify_live_zero", 1, len(c.text), True)
        c.text.extend(b"\xB8\x01\x00\x00\x00\xC3")
        out_o.write_bytes(c.build())
    elif target_id == "aarch64-windows":
        a = emitter.A64Asm()
        c = emitter.Coff64ObjBuilder(emitter.COFF_MACHINE_ARM64)
        c.add_def("s1_init_argv", 1, a.pos_b(), True)
        a.emit(emitter.A64_RET)
        c.add_def("zed_main", 1, a.pos_b(), True)
        a.emit(emitter.a64_stp_pre(29, 30, 16))
        a.bl_sym("__rt_state_base", emitter.IMAGE_REL_ARM64_BRANCH26)
        a.emit(emitter.a64_movz(0, 0), emitter.a64_ldp_post(29, 30, 16), emitter.A64_RET)
        c.add_def("s1_int_return_main", 1, a.pos_b(), True)
        a.emit(emitter.A64_RET)
        c.add_def("s1_verify_live_zero", 1, a.pos_b(), True)
        a.emit(emitter.a64_movz(0, 1), emitter.A64_RET)
        c.text.extend(a.finish())
        for roff, sym, rtype, _radd in a.relocs:
            c.add_reloc(roff, sym, rtype)
        out_o.write_bytes(c.build())
    else:
        raise AssertionError(target_id)


def test_01_scripts_syntax_and_no_x64_only_die() -> None:
    """Scripts parse cleanly and have ZERO `x86_64-linux only` rejections."""
    with tempfile.TemporaryDirectory(prefix="agy60k_t01_") as td:
        work = Path(td)
        run_cmd(["bash", "-n", str(RELEASE_SH), str(TEST_SUITES_SH)])
        pyc_env = dict(os.environ, PYTHONPYCACHEPREFIX=str(work / "pyc"))
        run_cmd(
            [
                sys.executable,
                "-m",
                "py_compile",
                str(EMITTER_PY),
                str(REPO_ROOT / "scripts/test_stage_z20e_release_zero_c_shim.py"),
                str(Path(__file__).resolve()),
            ],
            env=pyc_env,
        )
        for script_p in (RELEASE_SH, TEST_SUITES_SH):
            txt = script_p.read_text(encoding="utf-8")
            assert "x86_64-linux only" not in txt, f"stale 'x86_64-linux only' die found in {script_p}"


def test_02_fail_closed_controls_for_cross_targets() -> None:
    """Non-native targets fail closed; --cc / --ld gcc fail closed across all 6 targets."""
    with tempfile.TemporaryDirectory(prefix="agy60k_t02_") as td:
        work = Path(td)
        env, hit_log = make_poison_cc_env(work)

        # Non-native targets must still fail closed
        for bad_tgt in ("wasm32-wasi", "mips64-linux"):
            assert_fails_closed(
                f"stage-pure-rt refuses {bad_tgt}",
                [
                    "bash",
                    str(RELEASE_SH),
                    "stage-pure-rt",
                    "--target",
                    bad_tgt,
                    "--tier0-only",
                    "--stage-dir",
                    str(work / f"bad_{bad_tgt}"),
                ],
                env=env,
            )
            assert_fails_closed(
                f"check_all_test_suites --zero-c-shim refuses {bad_tgt}",
                [
                    "bash",
                    str(TEST_SUITES_SH),
                    "--run-rtg",
                    "--zero-c-shim",
                    "--target",
                    bad_tgt,
                    "--file",
                    str(OS_SPEC_ZED),
                ],
                env=env,
                expect_substr="native elf/mach-o/pe targets only",
            )

        # All 6 non-x64-linux targets: no `x86_64-linux only` die, and --cc / --ld gcc rejected
        for tgt in SIX_CROSS_TARGETS:
            assert_fails_closed(
                f"print-link-cmd {tgt} forbids --cc gcc",
                ["bash", str(RELEASE_SH), "print-link-cmd", "--target", tgt, "--cc", "gcc"],
                env=env,
                expect_substr="forbids --cc",
            )
            assert_fails_closed(
                f"print-link-cmd {tgt} forbids --ld gcc",
                ["bash", str(RELEASE_SH), "print-link-cmd", "--target", tgt, "--ld", "gcc"],
                env=env,
                expect_substr="forbids",
            )
            # build-native --zero-c-shim must pass target gate and hit P82 plugin refusal (NOT x86_64-linux only!)
            proc = run_cmd(
                [
                    "bash",
                    str(RELEASE_SH),
                    "build-native",
                    "--target",
                    tgt,
                    "--tag",
                    "v0.9.1",
                    "--zero-c-shim",
                    "--stage-dir",
                    str(work / f"bn_{tgt}"),
                ],
                env=env,
                check=False,
            )
            combined = (proc.stdout + "\n" + proc.stderr).lower()
            assert proc.returncode != 0
            assert "x86_64-linux only" not in combined, f"{tgt}: unexpected x86_64-linux only error:\n{combined}"
            assert "refuses silent c-template" in combined, f"{tgt}: unexpected build-native error:\n{combined}"

        assert_zero_cc_hits(hit_log, "fail_closed_controls")


def test_03_all_6_targets_stage_pure_rt_and_os_tables() -> None:
    """Stage Tier-0 pure-Zed RT + print-link-cmd + audit startup & OS syscall/API tables for all 6 targets."""
    with tempfile.TemporaryDirectory(prefix="agy60k_t03_") as td:
        work = Path(td)
        env, hit_log = make_poison_cc_env(work)

        expected_link_fragments = {
            "aarch64-linux": ("ld.lld", "-m aarch64linux", "-static", "-nostdlib", "-e _start"),
            "riscv64-linux": ("ld.lld", "-m elf64lriscv", "-static", "-nostdlib", "-e _start"),
            "x86_64-macos": ("ld64.lld", "-arch x86_64", "-e _main", "-lSystem", "com.apple.security.cs.allow-jit"),
            "aarch64-macos": ("ld64.lld", "-arch arm64", "-e _main", "-lSystem", "com.apple.security.cs.allow-jit"),
            "x86_64-windows": ("lld-link", "/machine:x64", "/nodefaultlib", "/entry:mainCRTStartup", "kernel32.lib"),
            "aarch64-windows": ("lld-link", "/machine:arm64", "/nodefaultlib", "/entry:mainCRTStartup", "kernel32.lib"),
        }

        for tgt in SIX_CROSS_TARGETS:
            # 1. Dry-run succeeds with 0 C compiler hits
            dry = run_cmd(
                [
                    "bash",
                    str(RELEASE_SH),
                    "stage-pure-rt",
                    "--target",
                    tgt,
                    "--tier0-only",
                    "--dry-run",
                    "--stage-dir",
                    str(work / f"dry_{tgt}"),
                ],
                env=env,
            )
            assert f"STAGE_PURE_RT_DRY_RUN_OK: target={tgt}" in dry.stdout

            # 2. Real stage-pure-rt --tier0-only builds & audits lib/zed/rt/{libzed_rt_pure.a,zed_start.o}
            stage_dir = work / f"stage_{tgt}"
            stg = run_cmd(
                [
                    "bash",
                    str(RELEASE_SH),
                    "stage-pure-rt",
                    "--target",
                    tgt,
                    "--tier0-only",
                    "--stage-dir",
                    str(stage_dir),
                ],
                env=env,
            )
            assert f"PURE_RT_AUDIT_OK: target={tgt}" in stg.stderr
            assert not (stage_dir / "bin/lib").exists()

            archive_a = stage_dir / "lib/zed/rt/libzed_rt_pure.a"
            start_o = stage_dir / "lib/zed/rt/zed_start.o"
            assert archive_a.is_file() and archive_a.read_bytes()[:8] == b"!<arch>\n"
            assert start_o.is_file() and start_o.stat().st_size > 200

            # 3. Verify all 54 Tier-0 symbols present, 0 forbidden C-shim/CRT symbols
            pfx = "_" if tgt.endswith("-macos") else ""
            defs = nm_defined_syms(archive_a)
            missing = [f"{pfx}{s}" for s in REQUIRED_TIER0_SYMS if f"{pfx}{s}" not in defs]
            assert not missing, f"{tgt}: staged libzed_rt_pure.a missing Tier-0 symbols: {missing}"
            bad = sorted(
                s for s in (defs | nm_undef_syms(archive_a)) if any(tok in s.lower() for tok in FORBIDDEN_SUBSTRS)
            )
            assert not bad, f"{tgt}: forbidden symbols in archive: {bad}"

            # 4. Structural ELF64 / Mach-O 64 / COFF64 startup object audit
            audit_start_obj_bytes(tgt, start_o)

            # 5. Deep OS syscall translation / libSystem.B.dylib / Win32 API table audit
            audit_os_syscall_and_api_tables(tgt, work)

            # 6. print-link-cmd verification (0 C compiler / CRT tokens)
            lcmd = run_cmd(["bash", str(RELEASE_SH), "print-link-cmd", "--target", tgt], env=env).stdout.strip()
            for frag in expected_link_fragments[tgt]:
                assert frag in lcmd, f"{tgt}: print-link-cmd missing {frag!r}: {lcmd}"
            for bad_tok in ("gcc", "clang", "rt_shim", "main_shim", "-lc", "msvcrt", "ucrtbase"):
                assert bad_tok not in lcmd.lower(), f"{tgt}: forbidden token {bad_tok!r} in link cmd: {lcmd}"

        assert_zero_cc_hits(hit_log, "all_6_targets_stage_and_os_tables")


def test_04_all_6_targets_cross_link_zero_c_shim() -> None:
    """Link real ELF64/Mach-O64/PE32+ executables via `link-zero-c-shim` for all 6 targets (0 CC hits)."""
    with tempfile.TemporaryDirectory(prefix="agy60k_t04_") as td:
        work = Path(td)
        env, hit_log = make_poison_cc_env(work)

        for tgt in SIX_CROSS_TARGETS:
            stage_dir = work / f"link_stage_{tgt}"
            run_cmd(
                [
                    "bash",
                    str(RELEASE_SH),
                    "stage-pure-rt",
                    "--target",
                    tgt,
                    "--tier0-only",
                    "--stage-dir",
                    str(stage_dir),
                ],
                env=env,
            )
            archive_a = stage_dir / "lib/zed/rt/libzed_rt_pure.a"
            start_o = stage_dir / "lib/zed/rt/zed_start.o"
            user_o = work / f"user_{tgt}.o"
            build_minimal_user_stub_obj(tgt, user_o)
            out_exe = work / (f"app_{tgt}.exe" if tgt.endswith("-windows") else f"app_{tgt}")

            run_cmd(
                [
                    "bash",
                    str(RELEASE_SH),
                    "link-zero-c-shim",
                    "--target",
                    tgt,
                    "--start-obj",
                    str(start_o),
                    "--pure-rt-archive",
                    str(archive_a),
                    "--obj",
                    str(user_o),
                    "--out",
                    str(out_exe),
                ],
                env=env,
            )
            assert out_exe.is_file() and out_exe.stat().st_size > 1000
            raw = out_exe.read_bytes()

            if tgt == "aarch64-linux":
                assert raw[:4] == b"\x7fELF"
                e_type, e_mach = struct.unpack_from("<HH", raw, 16)
                assert e_type == 2 and e_mach == 183
            elif tgt == "riscv64-linux":
                assert raw[:4] == b"\x7fELF"
                e_type, e_mach = struct.unpack_from("<HH", raw, 16)
                e_flags = struct.unpack_from("<I", raw, 48)[0]
                assert e_type == 2 and e_mach == 243 and (e_flags & 4) == 4
            elif tgt in ("x86_64-macos", "aarch64-macos"):
                magic, cputype, _sub, filetype = struct.unpack_from("<IIII", raw, 0)
                want_cpu = 0x01000007 if tgt == "x86_64-macos" else 0x0100000C
                assert magic == 0xFEEDFACF and cputype == want_cpu and filetype == 2
                assert b"/usr/lib/libSystem.B.dylib" in raw
                assert b"com.apple.security.cs.allow-jit" in raw
                assert b"\xfa\xde\x0c\x02" in raw  # CodeDirectory blob
            elif tgt in ("x86_64-windows", "aarch64-windows"):
                assert raw[:2] == b"MZ"
                pe_off = struct.unpack_from("<I", raw, 0x3C)[0]
                assert raw[pe_off : pe_off + 4] == b"PE\x00\x00"
                mach = struct.unpack_from("<H", raw, pe_off + 4)[0]
                opt_magic = struct.unpack_from("<H", raw, pe_off + 24)[0]
                want_m = 0x8664 if tgt == "x86_64-windows" else 0xAA64
                assert mach == want_m and opt_magic == 0x020B
                assert b"kernel32.dll" in raw.lower()
                for bad in (b"msvcrt", b"ucrtbase", b"vcruntime", b"api-ms-win-crt", b"rt_shim"):
                    assert bad not in raw.lower()

        assert_zero_cc_hits(hit_log, "all_6_targets_cross_link_zero_c_shim")


def test_05_full_55_member_arm64_and_rv64_cross_compile_and_static_link() -> None:
    """When /tmp/s1_v25 (or ZED_CROSS_COMPILER) is available, build FULL 55-member RT + link real Zed app."""
    cand = os.environ.get("ZED_CROSS_COMPILER", "/tmp/s1_v25")
    compiler = Path(cand)
    if not (compiler.is_file() and os.access(compiler, os.X_OK)):
        return

    with tempfile.TemporaryDirectory(prefix="agy60k_t05_") as td:
        work = Path(td)
        env, hit_log = make_poison_cc_env(work)
        app_zed = work / "cross_app.zed"
        app_zed.write_text(REAL_CROSS_ZED_SRC, encoding="utf-8")
        readelf_bin = pick_tool("llvm-readelf", "readelf")

        for tgt, want_mach in (("aarch64-linux", "AArch64"), ("riscv64-linux", "RISC-V")):
            stage_dir = work / f"full_{tgt}"
            stg = run_cmd(
                [
                    "bash",
                    str(RELEASE_SH),
                    "stage-pure-rt",
                    "--target",
                    tgt,
                    "--compiler",
                    str(compiler),
                    "--stage-dir",
                    str(stage_dir),
                ],
                env=env,
            )
            assert f"PURE_RT_AUDIT_OK: target={tgt} members=55" in stg.stderr
            archive_a = stage_dir / "lib/zed/rt/libzed_rt_pure.a"
            start_o = stage_dir / "lib/zed/rt/zed_start.o"
            app_o = work / f"cross_app_{tgt}.o"
            out_exe = work / f"cross_app_{tgt}"

            run_cmd([str(compiler), "build", "--target", tgt, str(app_zed), "-o", str(app_o)], env=env)
            run_cmd(
                [
                    "bash",
                    str(RELEASE_SH),
                    "link-zero-c-shim",
                    "--target",
                    tgt,
                    "--start-obj",
                    str(start_o),
                    "--pure-rt-archive",
                    str(archive_a),
                    "--obj",
                    str(app_o),
                    "--out",
                    str(out_exe),
                ],
                env=env,
            )
            hdr = run_cmd([readelf_bin, "-h", str(out_exe)]).stdout
            assert "ELF64" in hdr and "EXEC" in hdr and want_mach in hdr
            phdrs = run_cmd([readelf_bin, "-l", str(out_exe)]).stdout
            assert "INTERP" not in phdrs and "DYNAMIC" not in phdrs
            dyn = run_cmd([readelf_bin, "-d", str(out_exe)]).stdout
            assert "NEEDED" not in dyn

        assert_zero_cc_hits(hit_log, "full_55_member_arm64_and_rv64_link")


def main() -> int:
    tests = (
        ("01_scripts_syntax_and_no_x64_only_die", test_01_scripts_syntax_and_no_x64_only_die),
        ("02_fail_closed_controls_for_cross_targets", test_02_fail_closed_controls_for_cross_targets),
        ("03_all_6_targets_stage_pure_rt_and_os_tables", test_03_all_6_targets_stage_pure_rt_and_os_tables),
        ("04_all_6_targets_cross_link_zero_c_shim", test_04_all_6_targets_cross_link_zero_c_shim),
        (
            "05_full_55_member_arm64_and_rv64_cross_compile_and_static_link",
            test_05_full_55_member_arm64_and_rv64_cross_compile_and_static_link,
        ),
    )
    for name, fn in tests:
        fn()
        print(f"PASS {name}")
    print(
        "ZERO_C_SHIM_CROSS_TARGETS_6_NON_X64_LINUX_OK "
        "(6/6 non-x86_64-linux targets: aarch64-linux, riscv64-linux, x86_64-macos, "
        "aarch64-macos, x86_64-windows, aarch64-windows; 0 CC invocations; "
        "ELF64/Mach-O64+JIT/PE32+ startup + OS syscall/API tables + cross-link verified)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
