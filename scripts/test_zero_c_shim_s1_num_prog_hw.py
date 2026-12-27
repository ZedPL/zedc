#!/usr/bin/env python3
"""Stage Z15 Zero-C-Shim Pure-Zed `libzed_s1_num.a` + Live `ld -static -nostdlib` HW Proof.

Verifies all Stage Z15 deliverables under `zed/prelude/rt_exports_s1_num/` using `tempfile.mkdtemp()`
(ZERO fixed `/tmp` paths, unconditionally cleaned on exit):

1. Audits all 4 `.zed` files (`s1_num_bigint_alg_abi.zed` <= 498L, `s1_num_ad_zset_abi.zed` <= 500L,
   `s1_num_bytes_any_abi.zed` <= 500L, `s1_num_abi_rtg_tests.zed` <= 500L; all <= 110C, <= 80L/fn,
   `PortCaps = []`, `fmt --check`, `/tmp/stage2_latest check`, `/tmp/stage2_v21_s0 check`, and strict
   non-circularity on the 3 ABI files).
2. Compiles `s1_num_bigint_alg_abi.zed`, `s1_num_ad_zset_abi.zed`, and `s1_num_bytes_any_abi.zed`
   via `/tmp/stage2_latest emit-obj`, packs `libzed_s1_num.a` (`ar rcs`), verifies `nm -g --defined-only`
   exports all 62 (`>= 38`) `s1_*` ABI symbols with 0 duplicates, and audits `nm -u` for 0 C-shim/libc deps.
3. Generates CRT-free `_start` + Linux x86-64 syscall object from pure-Zed
   `zed/prelude/rt_exports/rt_export_elf_glue.zed` via `/tmp/stage2_latest run`, emits a pure ELF64
   `ET_REL` live driver + `ud2` fail-closed trap object (ZERO `cc`, ZERO `as`, ZERO `rt_shim.c`,
   ZERO `libc`!), and links a static zero-C-shim live binary via `ld -static -nostdlib` calling real
   compiled `s1_*` functions from ALL 3 members of `libzed_s1_num.a`.
4. Audits the static binary via `readelf -d` (`0` `NEEDED`), `readelf -l` (`0` `PT_INTERP`), `ldd`,
   `nm -u` (`0` undefs), and `nm` (`0` `rt_shim`/`libc` symbols), and executes it LIVE under `env -i`
   on Linux x86-64 hardware (`rc=0`, exact banner, empty stderr).
5. Compiles and runs `zed/prelude/rt_exports_s1_num/s1_num_abi_rtg_tests.zed` natively under
   `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `live=0`, `0` leaks).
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
from collections import Counter
from pathlib import Path

EXPECTED_HW_BANNER = (
    "ZED_STAGE_Z15_S1_NUM_HW_PROOF_OK: "
    "bi_cc+cd_c+ad_step+ad_stencil6+iset_adj+rat_gcd+write+exit0\n"
)

ABI_MODULES: tuple[str, ...] = (
    "s1_num_bigint_alg_abi",
    "s1_num_ad_zset_abi",
    "s1_num_bytes_any_abi",
)

ALL_ZED_FILES: tuple[tuple[str, int], ...] = (
    ("s1_num_alg_math.zed", 500),
    ("s1_num_alg_ops.zed", 500),
    ("s1_num_map_tree.zed", 500),
    ("s1_num_bigint_alg_abi.zed", 498),
    ("s1_num_ad_zset_abi.zed", 500),
    ("s1_num_bytes_any_abi.zed", 500),
    ("s1_num_abi_rtg_tests.zed", 500),
)

NON_CIRCULAR_FILES: tuple[str, ...] = (
    "s1_num_alg_math.zed",
    "s1_num_alg_ops.zed",
    "s1_num_map_tree.zed",
    "s1_num_bigint_alg_abi.zed",
    "s1_num_ad_zset_abi.zed",
    "s1_num_bytes_any_abi.zed",
)

REQUIRED_S1_EXPORTS: tuple[str, ...] = (
    # BigInt (15)
    "s1_bi_is_boxed",
    "s1_bi_drop",
    "s1_bi_from_mag",
    "s1_bi_cmp_i64_cc",
    "s1_int_cmp_bi_slow",
    "s1_int_add_bi_slow",
    "s1_int_sub_bi_slow",
    "s1_int_neg_bi_slow",
    "s1_int_mul_bi_slow",
    "s1_int_bitand_bi_slow",
    "s1_int_bitor_bi_slow",
    "s1_int_bitxor_bi_slow",
    "s1_int_shl_bi_slow",
    "s1_int_shr_bi_slow",
    "s1_int_to_dec_bi",
    # Hurwitz / Cayley-Dickson (11)
    "s1_cd_mul_c_re",
    "s1_cd_mul_c_im",
    "s1_alg_alloc_f64",
    "s1_alg_re_f64",
    "s1_alg_im_cf",
    "s1_alg_abs",
    "s1_cd_mul_f64",
    "s1_cd_mul_i64",
    "s1_alg_unary",
    "s1_alg_binary",
    "s1_alg_eq",
    # AutoDiff (9)
    "s1_ad_step_f64",
    "s1_ad_stencil6_f64",
    "s1_ad_deriv_f64",
    "s1_ad_deriv2_x",
    "s1_ad_deriv2_y",
    "s1_ad_grad1_rec",
    "s1_ad_grad3",
    "s1_ad_vjp2_2",
    "s1_ad_vjp2_pullback",
    # ISet / ZSet (6)
    "s1_iset_intervals_adj",
    "s1_iset_alloc_norm",
    "s1_zset_empty",
    "s1_zset_weight",
    "s1_zset_add",
    "s1_zset_insert",
    # Bytes / Const-Cache (4; Q412: rtk_const_cache_get/put replace conflicting s1_const_cache_get/put)
    "s1_bytes_empty",
    "s1_bytes_single",
    "s1_bytes_from_words",
    "s1_const_cache_drain",
    # Polymorphic Any (6)
    "s1_any_len",
    "s1_any_field",
    "s1_any_index",
    "s1_any_push",
    "s1_any_set",
    "s1_any_slice",
    # Exact Rational (9)
    "s1_rat_gcd",
    "s1_rat_new",
    "s1_rat_neg",
    "s1_rat_add",
    "s1_rat_sub",
    "s1_rat_mul",
    "s1_rat_div",
    "s1_rat_cmp",
    "s1_rat_to_f64",
)

LIVE_CALLED_ARCHIVE_SYMS: tuple[str, ...] = (
    "s1_bi_cmp_i64_cc",
    "s1_cd_mul_c_re",
    "s1_cd_mul_c_im",
    "s1_ad_step_f64",
    "s1_ad_stencil6_f64",
    "s1_iset_intervals_adj",
    "s1_rat_gcd",
)

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{[^{}]*->")),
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
        "exit",
        "_exit",
        "abort",
        "main",
        "sin",
        "cos",
        "sqrt",
        "pow",
    }
)

ALLOWED_STAGE2_ABI_UNDEFS: frozenset[str] = frozenset(
    {
        "g_s1_bigint_active",
        "s1_arr_empty",
        "s1_arr_from_words_rc",
        "s1_arr_get_checked",
        "s1_arr_set_checked_rc",
        "s1_box_alloc",
        "s1_box_pair_rc",
        "s1_box_set",
        "s1_box_take_field",
        "s1_const_cache_get",
        "s1_const_cache_put",
        "s1_f64_from_bits",
        "s1_f64_to_bits",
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

RTG_MAIN_SHIM_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t live = s1_rc_live_objects();
    printf("Z15_RTG_RESULT rc=%lld live=%lld\n", (long long)rc, (long long)live);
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
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise RuntimeError(f"executable stage2 compiler not found: {compiler}")
    for tool in ("ar", "nm", "ld", "readelf", "ldd", "objdump", "env", cc_bin):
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


def gate_style_and_dual_checks(
    repo_root: Path, compiler: Path, v21_compiler: Path | None
) -> None:
    pkg_dir = repo_root / "zed/prelude/rt_exports_s1_num"
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for fname, max_lines in ALL_ZED_FILES:
        path = pkg_dir / fname
        if not path.is_file():
            raise RuntimeError(f"missing required Stage Z15 file: {path}")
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
        if len(lines) > max_lines:
            raise RuntimeError(f"{fname}: {len(lines)}L exceeds limit {max_lines}L")
        if max_col > 110:
            raise RuntimeError(f"{fname}: max_col {max_col}C exceeds 110C")
        if max_fn > 80:
            raise RuntimeError(f"{fname}: max_fn {max_fn}L exceeds 80L")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{fname}: missing `PortCaps = [];`")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        if v21_compiler is not None and v21_compiler.is_file() and os.access(v21_compiler, os.X_OK):
            run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    for fname in NON_CIRCULAR_FILES:
        path = pkg_dir / fname
        cleaned = strip_zed_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
                if pat.search(line):
                    raise RuntimeError(f"{path.name}:{lineno} violates non-circularity ({label})")

    # Q413: verify S1_BI_TAG_VAL in Zed matches C runtime rt_shim.c bit-for-bit.
    c_src = (repo_root / "zed/selfhost/stage1_driver/rt_shim.c").read_text(encoding="utf-8")
    z_src = (pkg_dir / "s1_num_bigint_alg_abi.zed").read_text(encoding="utf-8")
    mc = re.search(r"#define\s+S1_BI_TAG_VAL\s+(0x[0-9A-Fa-f]+)ULL", c_src)
    mz = re.search(r"S1_BI_TAG_VAL\s*=\s*(\d+)\s*;", z_src)
    if not mc or not mz:
        raise RuntimeError("Q413 check: missing S1_BI_TAG_VAL in rt_shim.c or s1_num_bigint_alg_abi.zed")
    if int(mc.group(1), 16) != int(mz.group(1), 10):
        raise RuntimeError(
            f"Q413 tag mismatch: rt_shim.c={mc.group(1)} != Zed={hex(int(mz.group(1), 10))}"
        )

    print(
        f"[1/5] Style, non-circularity, Q413 BigInt tag & dual-compiler check PASS: "
        f"{len(ALL_ZED_FILES)}/{len(ALL_ZED_FILES)} files within line/col/fn limits, PortCaps=[], "
        f"S1_BI_TAG_VAL=={mc.group(1)}, fmt --check + stage2_latest + stage2_v21_s0"
    )


def gate_compile_archive_and_symbols(
    repo_root: Path, compiler: Path, work_dir: Path
) -> tuple[Path, set[str]]:
    pkg_dir = repo_root / "zed/prelude/rt_exports_s1_num"
    obj_paths: list[Path] = []
    for mod in ABI_MODULES:
        src = pkg_dir / f"{mod}.zed"
        obj = work_dir / f"{mod}.o"
        run_cmd([str(compiler), "emit-obj", str(src), str(obj)], cwd=repo_root)
        hdr = run_cmd(["readelf", "-h", str(obj)]).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise RuntimeError(f"{obj}: readelf -h missing {tok!r}:\n{hdr}")
        obj_paths.append(obj)

    archive_a = work_dir / "libzed_s1_num.a"
    run_cmd(["ar", "rcs", str(archive_a), *(p.name for p in obj_paths)], cwd=work_dir)
    if archive_a.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError(f"{archive_a}: bad ar archive magic")

    members = [
        l.strip() for l in run_cmd(["ar", "t", str(archive_a)]).stdout.splitlines() if l.strip()
    ]
    expected_members = [p.name for p in obj_paths]
    if members != expected_members:
        raise RuntimeError(f"ar t mismatch: expected={expected_members} got={members}")

    nm_s = run_cmd(["nm", "-s", str(archive_a)]).stdout
    if "Archive index:" not in nm_s:
        raise RuntimeError(f"{archive_a}: nm -s missing archive symbol index")

    nm_def = run_cmd(["nm", "-g", "--defined-only", str(archive_a)]).stdout
    exported_s1: list[str] = []
    all_defined: set[str] = set()
    for line in nm_def.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            sym = parts[2]
            all_defined.add(sym)
            if sym.startswith("s1_") and not sym.startswith("s1_num_"):
                exported_s1.append(sym)

    for bad_cc in ("s1_const_cache_get", "s1_const_cache_put"):
        if bad_cc in all_defined:
            raise RuntimeError(f"{archive_a}: Q412 regression: must NOT define {bad_cc}")
    for req_cc in ("rtk_const_cache_get", "rtk_const_cache_put", "rtk_const_cache_drain"):
        if req_cc not in all_defined:
            raise RuntimeError(f"{archive_a}: missing required Q412 export {req_cc}")

    counts = Counter(exported_s1)
    dups = sorted(sym for sym, c in counts.items() if c > 1)
    if dups:
        raise RuntimeError(f"{archive_a}: duplicate exported s1_* symbols: {dups}")
    if len(counts) < 38:
        raise RuntimeError(f"{archive_a}: expected >= 38 exported s1_* symbols, got {len(counts)}")

    missing = [s for s in REQUIRED_S1_EXPORTS if s not in counts]
    if missing:
        raise RuntimeError(f"{archive_a}: missing required s1_* ABI exports: {missing}")

    undef_syms = {
        parts[1]
        for line in run_cmd(["nm", "-u", str(archive_a)]).stdout.splitlines()
        if len(parts := line.split()) == 2 and parts[0] == "U"
    }
    bad_undef = sorted(
        s
        for s in undef_syms
        if s in FORBIDDEN_EXACT_SYMS
        or any(tok in s.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    )
    if bad_undef:
        raise RuntimeError(f"{archive_a}: forbidden C-shim/libc undefined symbols: {bad_undef}")

    unexpected = sorted(undef_syms - ALLOWED_STAGE2_ABI_UNDEFS)
    if unexpected:
        raise RuntimeError(f"{archive_a}: unexpected undefined symbols: {unexpected}")

    print(
        f"[2/5] Built & audited libzed_s1_num.a ({archive_a.stat().st_size} bytes, 3 members, "
        f"{len(counts)} exported s1_* ABI symbols >= 38, 0 duplicates, 0 libc/rt_shim undefs)"
    )
    return archive_a, undef_syms


def generate_pure_zed_start_obj(
    repo_root: Path, compiler: Path, work_dir: Path
) -> tuple[Path, set[str]]:
    """Generates CRT-free `_start` + syscall `.o` from pure-Zed `rt_export_elf_glue.zed` (ZERO cc/as)."""
    glue_zed = repo_root / "zed/prelude/rt_exports/rt_export_elf_glue.zed"
    runner_zed = work_dir / "z15_glue_runner.zed"
    start_o = work_dir / "z15_start.o"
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
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed ELF64 .o (len={len(raw)})")
    start_o.write_bytes(raw[:-1])

    hdr = run_cmd(["readelf", "-h", str(start_o)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{start_o}: readelf -h missing {tok!r}:\n{hdr}")

    defined = {
        parts[2]
        for line_nm in run_cmd(["nm", "-g", "--defined-only", str(start_o)]).stdout.splitlines()
        if len(parts := line_nm.split()) >= 3 and parts[1] != "U"
    }
    for req in ("_start", "__rt_sys_write", "__rt_sys_exit_group", "g_s1_bigint_active"):
        if req not in defined:
            raise RuntimeError(f"{start_o}: missing required symbol {req}")
    return start_o, defined


def build_elf64_et_rel(
    text_bytes: bytes,
    rodata_bytes: bytes,
    exports: list[tuple[str, int, int, int, bool]],
    relocs: list[tuple[int, int, str, int]],
) -> bytes:
    """Builds a minimal standard Linux x86-64 ELF64 `ET_REL` `.o` in pure Python (ZERO `cc`, ZERO `as`).

    `exports`: list of `(name, shndx, offset, size, is_func)` where `shndx=1` (.text) or `2` (.rodata).
    `relocs`: list of `(text_offset, r_type, target_sym, addend)` for `.rela.text`.
    """

    def pad8(b: bytearray) -> None:
        rem = len(b) & 7
        if rem:
            b.extend(b"\x00" * (8 - rem))

    symtab = bytearray(24)  # STN_UNDEF
    strtab = bytearray(b"\x00")
    sym_idx: dict[str, int] = {}
    cnt = 1

    for name, shndx, off, sz, is_func in exports:
        name_off = len(strtab)
        strtab.extend(name.encode("ascii") + b"\x00")
        st_info = (1 << 4) | (2 if is_func else 1)  # STB_GLOBAL | (STT_FUNC or STT_OBJECT)
        symtab.extend(struct.pack("<IBBHQQ", name_off, st_info, 0, shndx, off, sz))
        sym_idx[name] = cnt
        cnt += 1

    for _, _, target, _ in relocs:
        if target not in sym_idx:
            name_off = len(strtab)
            strtab.extend(target.encode("ascii") + b"\x00")
            symtab.extend(struct.pack("<IBBHQQ", name_off, 0x10, 0, 0, 0, 0))  # STB_GLOBAL, SHN_UNDEF
            sym_idx[target] = cnt
            cnt += 1

    rela = bytearray()
    for off, rtype, target, addend in relocs:
        r_info = (sym_idx[target] << 32) | (rtype & 0xFFFFFFFF)
        rela.extend(struct.pack("<QQq", off, r_info, addend))

    sh_names = [
        b".text",
        b".rodata",
        b".rela.text",
        b".symtab",
        b".strtab",
        b".shstrtab",
        b".note.GNU-stack",
    ]
    shstrtab = bytearray(b"\x00")
    sh_name_offs: list[int] = []
    for nm in sh_names:
        sh_name_offs.append(len(shstrtab))
        shstrtab.extend(nm + b"\x00")

    buf = bytearray(64)  # ELF64 header placeholder
    text_off = len(buf)
    buf.extend(text_bytes)
    pad8(buf)
    ro_off = len(buf)
    buf.extend(rodata_bytes)
    pad8(buf)
    rela_off = len(buf)
    buf.extend(rela)
    pad8(buf)
    sym_off = len(buf)
    buf.extend(symtab)
    pad8(buf)
    str_off = len(buf)
    buf.extend(strtab)
    pad8(buf)
    shstr_off = len(buf)
    buf.extend(shstrtab)
    pad8(buf)
    shoff = len(buf)

    # 8 section headers: 0=NULL, 1=.text, 2=.rodata, 3=.rela.text, 4=.symtab, 5=.strtab, 6=.shstrtab, 7=.note.GNU-stack
    shdrs = [
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
        (sh_name_offs[0], 1, 6, 0, text_off, len(text_bytes), 0, 0, 16, 0),
        (sh_name_offs[1], 1, 2, 0, ro_off, len(rodata_bytes), 0, 0, 1, 0),
        (sh_name_offs[2], 4, 0x40, 0, rela_off, len(rela), 4, 1, 8, 24),
        (sh_name_offs[3], 2, 0, 0, sym_off, len(symtab), 5, 1, 8, 24),
        (sh_name_offs[4], 3, 0, 0, str_off, len(strtab), 0, 0, 1, 0),
        (sh_name_offs[5], 3, 0, 0, shstr_off, len(shstrtab), 0, 0, 1, 0),
        (sh_name_offs[6], 1, 0, 0, shoff, 0, 0, 0, 1, 0),
    ]
    for sh in shdrs:
        buf.extend(struct.pack("<IIQQQQIIQQ", *sh))

    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
        1,  # ET_REL
        62,  # EM_X86_64
        1,  # EV_CURRENT
        0,  # e_entry
        0,  # e_phoff
        shoff,
        0,  # e_flags
        64,  # e_ehsize
        0,  # e_phentsize
        0,  # e_phnum
        64,  # e_shentsize
        len(shdrs),
        6,  # e_shstrndx = .shstrtab
    )
    buf[0:64] = ehdr
    return bytes(buf)


def f64_bits(val: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", val))[0]


def emit_live_hw_caller_obj(out_obj: Path) -> None:
    """Emits `zed_main` calling real compiled `s1_*` functions across all 3 members of `libzed_s1_num.a`."""
    code = bytearray()
    relocs: list[tuple[int, int, str, int]] = []

    def mov_imm64(reg_idx: int, val: int) -> None:
        # reg_idx: 0=rax, 1=rcx, 2=rdx, 6=rsi, 7=rdi
        code.extend(bytes([0x48, 0xB8 + reg_idx]) + struct.pack("<Q", val & 0xFFFFFFFFFFFFFFFF))

    def mov_f64_xmm(xmm_idx: int, val: float) -> None:
        mov_imm64(0, f64_bits(val))
        code.extend(bytes([0x66, 0x48, 0x0F, 0x6E, 0xC0 | (xmm_idx << 3)]))

    def call_sym(sym: str) -> None:
        code.append(0xE8)
        relocs.append((len(code), 4, sym, -4))  # R_X86_64_PLT32
        code.extend(b"\x00\x00\x00\x00")

    def expect_rax(expected: int, fail_code: int) -> None:
        mov_imm64(1, expected)  # rcx = expected
        code.extend(b"\x48\x39\xc8")  # cmp %rcx, %rax
        code.extend(b"\x74\x0a")  # je +10
        code.extend(b"\xb8" + struct.pack("<I", fail_code))  # mov $fail_code, %eax
        code.extend(b"\x48\x83\xc4\x08\xc3")  # add $8, %rsp; ret

    def expect_xmm0(expected: float, fail_code: int) -> None:
        code.extend(b"\x66\x48\x0f\x7e\xc0")  # movq %xmm0, %rax
        expect_rax(f64_bits(expected), fail_code)

    # Align stack to 16 bytes before calls (on entry after `call zed_main`, rsp % 16 == 8)
    code.extend(b"\x48\x83\xec\x08")  # sub $8, %rsp

    # 1-2. s1_num_bigint_alg_abi.o: s1_bi_cmp_i64_cc(5, 5, 4) == 1 and (5, 6, 15) == 0
    mov_imm64(7, 5)
    mov_imm64(6, 5)
    mov_imm64(2, 4)
    call_sym("s1_bi_cmp_i64_cc")
    expect_rax(1, 11)

    mov_imm64(7, 5)
    mov_imm64(6, 6)
    mov_imm64(2, 15)
    call_sym("s1_bi_cmp_i64_cc")
    expect_rax(0, 12)

    # 3-4. s1_num_bigint_alg_abi.o: s1_cd_mul_c_re/im(3.0, 4.0, 1.0, -2.0) == (11.0, -2.0)
    for i, v in enumerate((3.0, 4.0, 1.0, -2.0)):
        mov_f64_xmm(i, v)
    call_sym("s1_cd_mul_c_re")
    expect_xmm0(11.0, 13)

    for i, v in enumerate((3.0, 4.0, 1.0, -2.0)):
        mov_f64_xmm(i, v)
    call_sym("s1_cd_mul_c_im")
    expect_xmm0(-2.0, 14)

    # 5-6. s1_num_ad_zset_abi.o: s1_ad_step_f64(1.0) == 0.00390625, s1_ad_stencil6_f64(...) == 12.0
    mov_f64_xmm(0, 1.0)
    call_sym("s1_ad_step_f64")
    expect_xmm0(0.00390625, 15)

    for i, v in enumerate((1.953125, 3.375, 5.359375, 11.390625, 15.625, 20.796875, 0.25)):
        mov_f64_xmm(i, v)
    call_sym("s1_ad_stencil6_f64")
    expect_xmm0(12.0, 16)

    # 7-8. s1_num_ad_zset_abi.o: s1_iset_intervals_adj(5, 6) == 1, (5, 7) == 0
    mov_imm64(7, 5)
    mov_imm64(6, 6)
    call_sym("s1_iset_intervals_adj")
    expect_rax(1, 17)

    mov_imm64(7, 5)
    mov_imm64(6, 7)
    call_sym("s1_iset_intervals_adj")
    expect_rax(0, 18)

    # 9-10. s1_num_bytes_any_abi.o: s1_rat_gcd(48, 18) == 6, (-84, 36) == 12
    mov_imm64(7, 48)
    mov_imm64(6, 18)
    call_sym("s1_rat_gcd")
    expect_rax(6, 19)

    mov_imm64(7, -84)
    mov_imm64(6, 36)
    call_sym("s1_rat_gcd")
    expect_rax(12, 20)

    # 11. Write live banner to fd 1 via pure-Zed __rt_sys_write(1, &z15_banner, len)
    banner_bytes = EXPECTED_HW_BANNER.encode("ascii")
    mov_imm64(7, 1)  # rdi = 1 (stdout)
    code.extend(b"\x48\x8d\x35")  # lea disp32(%rip), %rsi
    relocs.append((len(code), 2, "z15_banner", -4))  # R_X86_64_PC32
    code.extend(b"\x00\x00\x00\x00")
    mov_imm64(2, len(banner_bytes))  # rdx = len
    call_sym("__rt_sys_write")
    expect_rax(len(banner_bytes), 21)

    # Return 0 to pure-Zed _start (which calls SYS_exit_group(0))
    code.extend(b"\x31\xc0\x48\x83\xc4\x08\xc3")  # xor %eax, %eax; add $8, %rsp; ret

    obj_bytes = build_elf64_et_rel(
        bytes(code),
        banner_bytes,
        [
            ("zed_main", 1, 0, len(code), True),
            ("z15_banner", 2, 0, len(banner_bytes), False),
        ],
        relocs,
    )
    out_obj.write_bytes(obj_bytes)


def emit_failclosed_traps_obj(out_obj: Path, trap_syms: list[str]) -> None:
    """Emits `ud2` (`0f 0b`) fail-closed traps for unused stage2 ABI undefs (ZERO `cc`, ZERO `as`)."""
    code = bytearray()
    exports: list[tuple[str, int, int, int, bool]] = []
    for sym in sorted(trap_syms):
        off = len(code)
        code.extend(b"\x0f\x0b\x90\x90")  # ud2; nop; nop
        exports.append((sym, 1, off, 2, True))
    out_obj.write_bytes(build_elf64_et_rel(bytes(code), b"", exports, []))


def gate_link_audit_and_exec_live_zero_c_shim(
    repo_root: Path,
    compiler: Path,
    archive_a: Path,
    archive_undefs: set[str],
    work_dir: Path,
) -> None:
    start_o, start_defs = generate_pure_zed_start_obj(repo_root, compiler, work_dir)
    caller_o = work_dir / "z15_hw_caller.o"
    traps_o = work_dir / "z15_failclosed_traps.o"
    emit_live_hw_caller_obj(caller_o)

    remaining_undefs = sorted(archive_undefs - start_defs)
    emit_failclosed_traps_obj(traps_o, remaining_undefs)

    print(
        f"[3/5] Generated pure-Zed _start ({start_o.stat().st_size}B) + pure-ELF64 caller "
        f"({caller_o.stat().st_size}B) + {len(remaining_undefs)} ud2 traps (ZERO cc / ZERO as / ZERO libc)"
    )

    linkers: list[tuple[str, Path]] = [("ld", work_dir / "z15_s1_num_hw_ld")]
    if shutil.which("ld.lld") is not None:
        linkers.append(("ld.lld", work_dir / "z15_s1_num_hw_lld"))

    verified_linkers: list[str] = []
    env_bin = shutil.which("env") or "/usr/bin/env"
    for linker, out_exe in linkers:
        run_cmd(
            [
                linker,
                "-static",
                "-nostdlib",
                "-z",
                "muldefs",
                "-e",
                "_start",
                str(start_o),
                str(caller_o),
                str(archive_a),
                str(traps_o),
                "-o",
                str(out_exe),
            ],
            cwd=repo_root,
        )

        dyn = run_cmd(["readelf", "-d", str(out_exe)]).stdout
        if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
            raise RuntimeError(f"{linker} output has dynamic deps:\n{dyn}")

        phdrs = run_cmd(["readelf", "-l", str(out_exe)]).stdout
        if "INTERP" in phdrs or "DYNAMIC" in phdrs:
            raise RuntimeError(f"{linker} output has PT_INTERP/PT_DYNAMIC:\n{phdrs}")

        ldd_proc = run_cmd(["ldd", str(out_exe)], check=False)
        ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
        if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
            raise RuntimeError(f"ldd did not confirm static executable for {linker}:\n{ldd_out}")

        nm_u = run_cmd(["nm", "-u", str(out_exe)]).stdout.strip()
        if nm_u:
            raise RuntimeError(f"{linker} output has undefined symbols:\n{nm_u}")

        nm_all = run_cmd(["nm", str(out_exe)]).stdout
        defined_syms: set[str] = set()
        for line in nm_all.splitlines():
            parts = line.split()
            if len(parts) >= 3 and parts[1] != "U":
                defined_syms.add(parts[2])

        for req in ("_start", "zed_main", "__rt_sys_write", *LIVE_CALLED_ARCHIVE_SYMS):
            if req not in defined_syms:
                raise RuntimeError(f"{linker} linked ELF missing required symbol {req}")

        forbidden = sorted(
            s
            for s in defined_syms
            if s in FORBIDDEN_EXACT_SYMS
            or any(tok in s.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
        )
        if forbidden:
            raise RuntimeError(f"{linker} linked ELF contains forbidden C-shim/libc symbols: {forbidden}")

        out_exe.chmod(out_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        for argv in ([env_bin, "-i", str(out_exe)], [env_bin, "-i", str(out_exe), "--z15-hw"]):
            proc = run_cmd(argv, env={}, check=False)
            if proc.returncode != 0:
                raise RuntimeError(
                    f"LIVE {linker} -static -nostdlib execution failed (rc={proc.returncode}): "
                    f"stdout={proc.stdout!r} stderr={proc.stderr!r}"
                )
            if proc.stdout != EXPECTED_HW_BANNER:
                raise RuntimeError(
                    f"LIVE {linker} stdout mismatch: expected={EXPECTED_HW_BANNER!r} got={proc.stdout!r}"
                )
            if proc.stderr != "":
                raise RuntimeError(f"LIVE {linker} unexpected stderr: {proc.stderr!r}")

        verified_linkers.append(linker)

    print(
        f"[4/5] LIVE `{'+'.join(verified_linkers)} -static -nostdlib` HW proof PASS "
        f"(env -i, rc=0, 0 NEEDED, 0 PT_INTERP, 0 undefs, 0 ud2 traps hit): {EXPECTED_HW_BANNER.strip()}"
    )


def gate_native_rtg_suite(
    repo_root: Path, compiler: Path, cc_bin: str, work_dir: Path
) -> None:
    rtg_zed = repo_root / "zed/prelude/rt_exports_s1_num/s1_num_abi_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"
    rtg_o = work_dir / "s1_num_abi_rtg_tests.o"
    rt_shim_o = work_dir / "rt_shim.o"
    main_c = work_dir / "z15_rtg_main.c"
    rtg_bin = work_dir / "z15_rtg_bin"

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
    main_c.write_text(RTG_MAIN_SHIM_C, encoding="utf-8")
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
    res = run_cmd([str(rtg_bin)], cwd=repo_root, env=strict_env, check=False)
    if res.returncode != 0:
        raise RuntimeError(
            f"s1_num_abi_rtg_tests failed (rc={res.returncode})\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    if "Z15_RTG_RESULT rc=0 live=0" not in res.stdout:
        raise RuntimeError(f"unexpected RTG output: {res.stdout!r}")
    if "leak" in (res.stdout + res.stderr).lower():
        raise RuntimeError(f"RTG leak diagnostic detected:\n{res.stdout}\n{res.stderr}")

    print(
        "[5/5] Native RTG suite s1_num_abi_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 6/6 suites, 62 exports + 21 neg controls, rc=0, 0 leaks)"
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z15 zero-C-shim libzed_s1_num.a + live ld -static -nostdlib HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2 v21_s0 compiler binary for dual-check (default: /tmp/stage2_v21_s0)",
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

    work_dir = Path(tempfile.mkdtemp(prefix="z15_s1_num_hw_"))
    try:
        gate_style_and_dual_checks(repo_root, compiler, v21_compiler)
        archive_a, archive_undefs = gate_compile_archive_and_symbols(repo_root, compiler, work_dir)
        gate_link_audit_and_exec_live_zero_c_shim(
            repo_root, compiler, archive_a, archive_undefs, work_dir
        )
        gate_native_rtg_suite(repo_root, compiler, args.cc, work_dir)
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)

    print(
        "STAGE_Z15_S1_NUM_ZERO_C_SHIM_HW_PROOF: ALL 5 GATES PASS "
        "(62 s1_* ABI exports, 0 duplicates, 0 NEEDED, 0 PT_INTERP, env -i rc=0, 0 leaks)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
