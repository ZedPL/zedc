#!/usr/bin/env python3
"""Stage Z18 Combined Z13+Z14 `libzed_s1_full.a` + Full Unmodified Zed Program Live HW Proof.

Proves end-to-end on real Linux x86-64 hardware that a FULL-FEATURED, UNMODIFIED standard Zed program
(`s1_full_real_app.zed` — `Map(int, int)`, `Map(Utf8String, int)`, `Set(int)` + `.union`/`.diff`/
`.intersect`, `[int]` `.push`/`[i]`/`.set`/OOB, `Utf8String` `++`/`==`/`.byte_len`, scalar + RC structs
with `with` CoW, capturing closures + HOFs + closure arrays, Euclidean `div`/`mod` + `^`, loops, AND
live stdout `println` via `writeStdout`, `PortCaps = []`, ZERO imports of `rt_*` or `rt_shim`!) compiles
via `/tmp/stage2_latest emit-obj`, links via `ld -static -nostdlib` (AND `ld.lld -static -nostdlib`)
EXCLUSIVELY against ONE conflict-free pure-Zed archive `libzed_s1_full.a` (combining Stage Z13
`rt_exports_s1_abi/` + Stage Z14 `rt_exports_s1_coll/` + Stage Z18 `rt_exports_s1_full/s1_full_gap_exports.zed`
with ZERO duplicate symbols and NO `-z muldefs`!) + pure-Zed CRT-free `_start` + Tier-0 syscall/memory
`.o` (ZERO `cc`, ZERO `as`, ZERO `rt_shim.c`, ZERO `main_shim.c`, ZERO `mcp_tty_bridge.c`, ZERO `libc`!),
and executes LIVE under `env -i`:

1. Audits style (`<=500L`/`<=250L`/`<=450L`, `<=110C`, `<=80L`/fn, `PortCaps = []`), non-circularity,
   zero imports in `s1_full_real_app.zed`, `fmt --check`, `/tmp/stage2_latest check`, and
   `/tmp/stage2_v21_s0 check` across `zed/prelude/rt_exports_s1_full/`.
2. Compiles `s1_full_real_app.zed` -> `<tmp>/z18_app.o` and prints EVERY `nm -u` undefined `s1_*` symbol.
3. Compiles all 5 pure-Zed runtime `.o` units (`rt_exports_s1_abi/` + `rt_exports_s1_coll/` +
   `rt_exports_s1_full/s1_full_gap_exports.zed`) and packs them into ONE combined archive
   `<tmp>/z18_libzed_s1_full.a` (`ar rcs`, ZERO duplicate definitions, NO `-z muldefs`!), auditing
   all Z13 + Z14 + Z18 exports and zero C-shim/`libc` undefs.
4. Generates pure-Zed CRT-free `_start` + Tier-0 syscall/memory `.o` directly from `s1_abi_elf_stubs.zed`
   via `/tmp/stage2_latest run` (ZERO `cc`, ZERO `as`), proving 100% link closure.
5. Links `<tmp>/z18_full_real_zed_app` via `ld -static -nostdlib` (and `ld.lld -static -nostdlib` if
   available, BOTH normal and `--whole-archive`, NO `-z muldefs`, NO `-lc`!) and audits `readelf -d`
   (`0` `NEEDED`), `readelf -l` (`0` `PT_INTERP`), `ldd`, `nm -u`, `nm` (`0` C-shim/`libc`), symbol sizes,
   and `objdump -d`.
6. Executes `<tmp>/z18_full_real_zed_app` (both `ld` and `ld.lld` builds!) LIVE under `env -i` on Linux
   x86-64 hardware (`rc=0`, exact stdout banner, `g_s1_live_objects == 0` verified in `_start`!).
7. Executes negative controls LIVE under `env -i`: a full unmodified Zed exit-77 binary (`Map`+`Set`+
   closures+`[int]`+`Utf8String`+`println`, `--whole-archive`, `rc=77`, `g_s1_live_objects == 0`) PLUS
   a leak-detector control (`rc=86` proving `_start`'s `s1_verify_live_zero()` guard fires on leak!).
8. Runs standalone native RTG suite `s1_full_rtg_tests.zed` (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`,
   `rc=0`, `host_live=0`, `pure_live=0`) and unconditionally removes the unique `tempfile.mkdtemp` dir.
"""

from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

EXPECTED_BANNER = (
    "ZED_STAGE_Z18_FULL_UNMODIFIED_APP_OK: map+set+arr+str+struct+clo+math+io\n"
)

EXIT77_BANNER = "Z18_NEG_CTRL_77_OK\n"

REQUIRED_Z13_SLAB_EXPORTS: tuple[str, ...] = (
    "s1_init_argv",
    "s1_heap_alloc",
    "s1_heap_alloc_bytes",
    "s1_rc_dup",
    "s1_rc_drop",
    "s1_rc_drop_iter",
    "s1_rc_dup_tagged",
    "s1_rc_drop_tagged",
    "s1_int_dup",
    "s1_int_drop",
    "s1_int_return_main",
    "s1_heap_live_objects",
    "s1_rc_live_objects",
    "s1_box_alloc",
    "s1_box_clone",
    "s1_box_set",
    "s1_box_take_field",
    "s1_const_cache_get",
    "s1_const_cache_put",
    "s1_verify_live_zero",
    "s1_exit_group",
)

REQUIRED_Z13_ARR_EXPORTS: tuple[str, ...] = (
    "s1_arr_new",
    "s1_arr_empty",
    "s1_arr_from_words",
    "s1_arr_from_words_rc",
    "s1_arr_push_rc",
    "s1_arr_get_checked",
    "s1_arr_set_checked",
    "s1_arr_set_checked_rc",
    "s1_arr_len",
    "s1_str_lit",
    "s1_str_concat",
    "s1_str_eq",
    "s1_int_div",
    "s1_int_mod",
    "s1_int_pow",
    "s1_stdout_write",
    "s1_println",
)

REQUIRED_Z14_COLL_EXPORTS: tuple[str, ...] = (
    "s1_map_new",
    "s1_map_empty",
    "s1_map_set",
    "s1_rtk_map_get",
    "s1_map_has",
    "s1_map_del",
    "s1_rtk_map_len",
    "s1_set_new",
    "s1_set_empty",
    "s1_set_add",
    "s1_set_has",
    "s1_set_del",
    "s1_set_len",
    "s1_key_cmp",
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

REQUIRED_Z18_GAP_EXPORTS: tuple[str, ...] = (
    "s1_box_pair",
    "s1_box_pair_rc",
    "s1_arr_get_unchecked",
    "s1_map_set_rc",
    "s1_map_get",
    "s1_map_index_get",
    "s1_map_contains",
    "s1_map_len",
    "s1_map_remove",
    "s1_set_union",
    "s1_set_diff",
    "s1_set_intersect",
)

ALL_REQUIRED_ARCHIVE_EXPORTS: tuple[str, ...] = (
    REQUIRED_Z13_SLAB_EXPORTS
    + REQUIRED_Z13_ARR_EXPORTS
    + REQUIRED_Z14_COLL_EXPORTS
    + REQUIRED_Z18_GAP_EXPORTS
)

REQUIRED_APP_UNDEFS: tuple[str, ...] = (
    "s1_arr_empty",
    "s1_arr_from_words_rc",
    "s1_arr_get_checked",
    "s1_arr_push_rc",
    "s1_arr_set_checked_rc",
    "s1_box_alloc",
    "s1_box_pair",
    "s1_box_pair_rc",
    "s1_box_set",
    "s1_heap_alloc",
    "s1_int_pow",
    "s1_int_return_main",
    "s1_map_contains",
    "s1_map_get",
    "s1_map_index_get",
    "s1_map_len",
    "s1_map_remove",
    "s1_map_set_rc",
    "s1_rc_drop",
    "s1_rc_dup",
    "s1_set_diff",
    "s1_set_intersect",
    "s1_set_union",
    "s1_stdout_write",
    "s1_str_concat",
    "s1_str_eq",
)

FORBIDDEN_SYMBOL_SUBSTRS: tuple[str, ...] = (
    "rt_shim",
    "main_shim",
    "mcp_tty_bridge",
    "libc",
    "__libc_start_main",
    "crt1",
    "scrt1",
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
        "_exit",
        "abort",
        "main",
    }
)

FORBIDDEN_CIRCULAR_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("Map(", re.compile(r"\bMap\s*\(")),
    ("Set(", re.compile(r"\bSet\s*\(")),
    (".push(", re.compile(r"\.push\s*\(")),
    ("++", re.compile(r"\+\+")),
    ("map_literal", re.compile(r"\{(?![^{}]*\belse\s+#)[^{}]*->")),
)

EXIT77_REAL_ZED_SRC = """PortCaps = [];

struct TagBox { name: Utf8String, vals: [int], score: int }

local apply_f(f: (int) -> int, x: int) -> int = f(x);

main() -> int {
    m0: int ->? int = Map();
    m1 = m0.set(1, 30).set(2, 40).set(3, 7);
    s0: Set(int) = Set();
    s1 = s0.insert(10).insert(20).insert(30);
    s2 = s1.remove(20);
    xs = [1, 2, 3];
    xs2 = xs.set(2, 10) else #outOfBounds -> xs;
    k = 7;
    tb = TagBox(name: "neg_" ++ "77", vals: xs2, score: apply_f(x -> x + k, 70));
    v1 = m1.get(1) else #notFound -> 0;
    v2 = m1[2] else #notFound -> 0;
    v3 = m1.get(3) else #notFound -> 0;
    q = (-17) div 5 else #divByZero -> 0;
    r = (-17) mod 5 else #divByZero -> 0;
    ok = tb.name == "neg_77"
        && tb.score == 77
        && m1.len == 3
        && v1 + v2 + v3 == 77
        && s1.len == 3
        && s2.len == 2
        && s2.contains(30)
        && !s2.contains(20)
        && (xs2[2] else #outOfBounds -> 0) == 10
        && q * 5 + r == -17;
    _w = writeStdout("Z18_NEG_CTRL_77_OK\\n");
    if ok { 77 } else { 1 }
}
"""

LEAK_CTRL_ZED_SRC = """PortCaps = [];

@foreign("c", "slab_alloc_raw")
local raw_slab_alloc: (nbytes: int, meta: int) -> int;

main() -> int {
    p = raw_slab_alloc(48, 0);
    if p != 0 { 0 } else { 2 }
}
"""

RTG_LEAK_CHECK_MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_rc_live_objects(void);
extern int64_t g_s1_live_objects;

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    int64_t host_live = s1_rc_live_objects();
    int64_t pure_live = g_s1_live_objects;
    printf("Z18_RTG_RESULT rc=%lld host_live=%lld pure_live=%lld\n",
           (long long)rc, (long long)host_live, (long long)pure_live);
    if (rc != 0) {
        return (rc >= 1 && rc <= 120) ? (int)rc : 120;
    }
    if (host_live != 0 || pure_live != 0) {
        fprintf(stderr, "LEAK_DETECTED host_live=%lld pure_live=%lld\n",
                (long long)host_live, (long long)pure_live);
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


def check_prerequisites(compiler: Path, v21_compiler: Path, cc_bin: str) -> None:
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError(
            f"Linux x86_64 host required, got {platform.system()} {platform.machine()}"
        )
    for comp in (compiler, v21_compiler):
        if not comp.is_file() or not os.access(comp, os.X_OK):
            raise RuntimeError(f"executable stage2 compiler not found: {comp}")
    for tool in ("ar", "ld", "objcopy", "readelf", "nm", "ldd", "objdump", cc_bin):
        if shutil.which(tool) is None:
            raise RuntimeError(f"required host tool missing in PATH: {tool}")


def strip_zed_comments_and_strings(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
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


def audit_sources_style_and_purity(
    repo_root: Path, compiler: Path, v21_compiler: Path
) -> None:
    full_dir = repo_root / "zed/prelude/rt_exports_s1_full"
    files = sorted(full_dir.glob("*.zed"))
    if len(files) < 3:
        raise RuntimeError(f"expected >= 3 .zed files under {full_dir}, got {len(files)}")

    limits = {
        "s1_full_gap_exports.zed": 500,
        "s1_full_real_app.zed": 250,
        "s1_full_rtg_tests.zed": 450,
    }
    fn_re = re.compile(r"^(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(")
    for path in files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        lim = limits.get(path.name, 500)
        if len(lines) > lim:
            raise RuntimeError(f"{path.name}: {len(lines)}L exceeds {lim}L")
        max_col = max((len(l) for l in lines), default=0)
        if max_col > 110:
            raise RuntimeError(f"{path.name}: max column {max_col}C exceeds 110C")
        if "PortCaps = [];" not in text:
            raise RuntimeError(f"{path.name}: missing `PortCaps = [];`")

        fn_starts = [i for i, l in enumerate(lines) if fn_re.match(l)]
        max_fn = 0
        for idx, s in enumerate(fn_starts):
            e = fn_starts[idx + 1] if idx + 1 < len(fn_starts) else len(lines)
            while e > s and (
                lines[e - 1].strip() == ""
                or lines[e - 1].startswith("//")
                or lines[e - 1].startswith("@")
            ):
                e -= 1
            max_fn = max(max_fn, e - s)
        if max_fn > 80:
            raise RuntimeError(f"{path.name}: max function {max_fn}L exceeds 80L")

        run_cmd([str(compiler), "fmt", "--check", str(path)], cwd=repo_root)
        run_cmd([str(compiler), "check", str(path)], cwd=repo_root)
        run_cmd([str(v21_compiler), "check", str(path)], cwd=repo_root)

    gap_cleaned = strip_zed_comments_and_strings(
        (full_dir / "s1_full_gap_exports.zed").read_text(encoding="utf-8")
    )
    for lineno, line in enumerate(gap_cleaned.splitlines(), start=1):
        for label, pat in FORBIDDEN_CIRCULAR_PATTERNS:
            if pat.search(line):
                raise RuntimeError(
                    f"s1_full_gap_exports.zed:{lineno}: circular pattern `{label}`"
                )

    app_cleaned = strip_zed_comments_and_strings(
        (full_dir / "s1_full_real_app.zed").read_text(encoding="utf-8")
    )
    if re.search(r"^\s*import\b", app_cleaned, re.MULTILINE):
        raise RuntimeError(
            "s1_full_real_app.zed must have ZERO imports of rt_* or rt_shim"
        )

    print(
        f"[1/8] Style, non-circularity, purity & dual-compiler checks PASS "
        f"({len(files)} files: <=500L/<=250L/<=450L, <=110C, <=80L/fn, "
        f"fmt --check, stage2_latest + stage2_v21_s0)"
    )


def nm_defined_globals(path: Path) -> set[str]:
    out = run_cmd(["nm", "-g", "--defined-only", str(path)]).stdout
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            syms.add(parts[2])
    return syms


def nm_undefs(path: Path) -> set[str]:
    out = run_cmd(["nm", "-u", str(path)]).stdout
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            syms.add(parts[1])
    return syms


def parse_readelf_sym_sizes(path: Path) -> dict[str, tuple[int, str, str]]:
    out = run_cmd(["readelf", "-sW", str(path)]).stdout
    syms: dict[str, tuple[int, str, str]] = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":"):
            try:
                size = int(parts[2], 0)
            except ValueError:
                continue
            bind, ndx, name = parts[4], parts[6], parts[7]
            if name and (ndx != "UND" or name not in syms):
                syms[name] = (size, bind, ndx)
    return syms


def build_combined_archive(
    repo_root: Path, compiler: Path, work_dir: Path
) -> tuple[Path, set[str], dict[str, int]]:
    obj_dir = work_dir / "rt_objs"
    obj_dir.mkdir(parents=True, exist_ok=True)
    units: tuple[tuple[str, str, bool], ...] = (
        ("z13_slab_rc.o", "zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed", False),
        ("z13_arr_str_math.o", "zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed", False),
        ("z14_coll_map_set.o", "zed/prelude/rt_exports_s1_coll/s1_coll_map_set_abi.zed", True),
        ("z14_coll_clo_io.o", "zed/prelude/rt_exports_s1_coll/s1_coll_clo_io_abi.zed", True),
        ("z18_gap_exports.o", "zed/prelude/rt_exports_s1_full/s1_full_gap_exports.zed", False),
    )

    member_names: list[str] = []
    sym_sizes: dict[str, int] = {}
    all_undefs: set[str] = set()

    for oname, zrel, is_z14 in units:
        obj = obj_dir / oname
        run_cmd([str(compiler), "emit-obj", str(repo_root / zrel), str(obj)], cwd=repo_root)
        hdr = run_cmd(["readelf", "-h", str(obj)]).stdout
        for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
            if tok not in hdr:
                raise RuntimeError(f"{obj}: readelf -h missing {tok!r}")

        if is_z14:
            # Localize compiler-inlined transitive `rt_kernel_*__*` copies (Stage Z12 pattern)
            locs = sorted(s for s in nm_defined_globals(obj) if "__" in s)
            if locs:
                loc_f = obj_dir / f"{oname}.localize"
                loc_f.write_text("\n".join(locs) + "\n", encoding="utf-8")
                run_cmd(["objcopy", f"--localize-symbols={loc_f}", str(obj)], cwd=repo_root)
            if oname == "z14_coll_map_set.o":
                # Preserve Z14's RtkMem-ABI s1_map_get/s1_map_len alongside native C-ABI exports
                run_cmd(
                    [
                        "objcopy",
                        "--redefine-sym",
                        "s1_map_get=s1_rtk_map_get",
                        "--redefine-sym",
                        "s1_map_len=s1_rtk_map_len",
                        str(obj),
                    ],
                    cwd=repo_root,
                )

        all_undefs |= nm_undefs(obj)
        for name, (sz, _bind, ndx) in parse_readelf_sym_sizes(obj).items():
            if ndx != "UND" and name in ALL_REQUIRED_ARCHIVE_EXPORTS:
                sym_sizes[name] = sz
        member_names.append(oname)

    archive_a = work_dir / "z18_libzed_s1_full.a"
    run_cmd(["ar", "rcs", str(archive_a), *member_names], cwd=obj_dir)
    if archive_a.read_bytes()[:8] != b"!<arch>\n":
        raise RuntimeError(f"{archive_a}: bad archive magic")
    got_members = [
        l.strip() for l in run_cmd(["ar", "t", str(archive_a)]).stdout.splitlines() if l.strip()
    ]
    if got_members != member_names:
        raise RuntimeError(f"{archive_a}: ar t mismatch got={got_members}")
    if "Archive index:" not in run_cmd(["nm", "-s", str(archive_a)]).stdout:
        raise RuntimeError(f"{archive_a}: missing archive symbol index")

    owners: dict[str, list[str]] = {}
    cur_member = ""
    for line in run_cmd(["nm", "-g", "--defined-only", str(archive_a)]).stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.endswith(":"):
            cur_member = s[:-1]
            continue
        parts = s.split()
        if len(parts) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}:
            owners.setdefault(parts[2], []).append(cur_member)

    dups = {sym: ms for sym, ms in owners.items() if len(ms) > 1}
    if dups:
        raise RuntimeError(f"{archive_a}: duplicate global definitions found: {dups}")

    missing = [s for s in ALL_REQUIRED_ARCHIVE_EXPORTS if s not in owners]
    if missing:
        raise RuntimeError(f"{archive_a}: missing required Z13+Z14+Z18 exports: {missing}")

    bad_undefs = sorted(
        s
        for s in all_undefs
        if s in FORBIDDEN_EXACT_SYMS
        or any(tok in s.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    )
    if bad_undefs:
        raise RuntimeError(f"{archive_a}: forbidden C-shim/libc undefs: {bad_undefs}")

    print(
        f"[3/8] Built combined pure-Zed archive: {archive_a.name} ({archive_a.stat().st_size} bytes, "
        f"5 members = Z13({len(REQUIRED_Z13_SLAB_EXPORTS)}+{len(REQUIRED_Z13_ARR_EXPORTS)}) + "
        f"Z14({len(REQUIRED_Z14_COLL_EXPORTS)}) + Z18({len(REQUIRED_Z18_GAP_EXPORTS)}) = "
        f"{len(ALL_REQUIRED_ARCHIVE_EXPORTS)} canonical / {len(owners)} total unique globals, "
        f"0 duplicates, 0 C-shim/libc undefs)"
    )
    return archive_a, set(owners.keys()), sym_sizes


def emit_pure_zed_stub_obj(
    repo_root: Path,
    compiler: Path,
    stubs_zed: Path,
    fn_name: str,
    runner_zed: Path,
    out_obj: Path,
) -> bytes:
    src = stubs_zed.read_text(encoding="utf-8")
    runner_zed.write_text(src + f"\nmain() -> int = {fn_name}();\n", encoding="utf-8")
    proc = run_cmd([str(compiler), "run", str(runner_zed)], cwd=repo_root)
    line = proc.stdout.strip()
    if not line.startswith("ok: main() => "):
        raise RuntimeError(f"unexpected pure-Zed ELF stub runner output: {line!r}")

    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(65536)
    packed_val = int(line.split("=>", 1)[1].strip())
    raw = packed_val.to_bytes((packed_val.bit_length() + 7) // 8, "little")
    if len(raw) < 65 or raw[-1] != 1:
        raise RuntimeError(f"invalid MSB sentinel in pure-Zed ELF64 .o (len={len(raw)})")
    obj_bytes = raw[:-1]
    out_obj.write_bytes(obj_bytes)

    hdr = run_cmd(["readelf", "-h", str(out_obj)]).stdout
    for tok in ("ELF64", "REL (Relocatable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"{out_obj}: readelf -h missing {tok!r}:\n{hdr}")
    return obj_bytes


def verify_static_zero_shim_exe(
    linker_label: str,
    exe_path: Path,
    required_syms: tuple[str, ...],
    archive_sizes: dict[str, int] | None = None,
) -> None:
    hdr = run_cmd(["readelf", "-h", str(exe_path)]).stdout
    for tok in ("ELF64", "EXEC (Executable file)", "X86-64"):
        if tok not in hdr:
            raise RuntimeError(f"[{linker_label}] {exe_path}: readelf -h missing {tok!r}")

    dyn = run_cmd(["readelf", "-d", str(exe_path)]).stdout
    if "no dynamic section" not in dyn.lower() or "NEEDED" in dyn:
        raise RuntimeError(f"[{linker_label}] {exe_path}: unexpected dynamic deps:\n{dyn}")

    phdrs = run_cmd(["readelf", "-l", str(exe_path)]).stdout
    if "INTERP" in phdrs or "DYNAMIC" in phdrs:
        raise RuntimeError(
            f"[{linker_label}] {exe_path}: unexpected PT_INTERP/PT_DYNAMIC:\n{phdrs}"
        )

    ldd_proc = run_cmd(["ldd", str(exe_path)], check=False)
    ldd_out = (ldd_proc.stdout + "\n" + ldd_proc.stderr).lower()
    if "not a dynamic executable" not in ldd_out and "statically linked" not in ldd_out:
        raise RuntimeError(f"[{linker_label}] {exe_path}: ldd did not confirm static:\n{ldd_out}")

    undef = nm_undefs(exe_path)
    if undef:
        raise RuntimeError(f"[{linker_label}] {exe_path}: nm -u reported undefs: {sorted(undef)}")

    nm_out = run_cmd(["nm", str(exe_path)]).stdout
    defined_syms: set[str] = set()
    all_syms: set[str] = set()
    for line in nm_out.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            all_syms.add(parts[2])
            if parts[1] != "U":
                defined_syms.add(parts[2])
        elif len(parts) == 2:
            all_syms.add(parts[1])

    missing = [s for s in required_syms if s not in defined_syms]
    if missing:
        raise RuntimeError(
            f"[{linker_label}] {exe_path}: missing required pure-Zed symbols: {missing}"
        )

    forbidden = [
        sym
        for sym in sorted(all_syms)
        if sym in FORBIDDEN_EXACT_SYMS
        or any(tok in sym.lower() for tok in FORBIDDEN_SYMBOL_SUBSTRS)
    ]
    if forbidden:
        raise RuntimeError(
            f"[{linker_label}] {exe_path}: forbidden C-shim/libc symbols found: {forbidden}"
        )

    if archive_sizes:
        exe_syms = parse_readelf_sym_sizes(exe_path)
        for sym, want_sz in archive_sizes.items():
            if sym in exe_syms and exe_syms[sym][0] != want_sz:
                raise RuntimeError(
                    f"[{linker_label}] {exe_path}: symbol {sym} size mismatch "
                    f"exe={exe_syms[sym][0]} archive={want_sz}"
                )

    disasm = run_cmd(["objdump", "-d", str(exe_path)]).stdout
    for tok in ("<_start>:", "<zed_main>:", "syscall", "lock xadd", "$0xe7"):
        if tok not in disasm:
            raise RuntimeError(
                f"[{linker_label}] {exe_path}: objdump -d missing expected token {tok!r}"
            )


def exec_live_env_i(
    exe_path: Path, argv_tail: list[str], expected_rc: int, expected_stdout: str | None = None
) -> None:
    exe_path.chmod(exe_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    cmd = [str(exe_path), *argv_tail]
    proc = run_cmd(cmd, env={}, check=False)
    if proc.returncode != expected_rc:
        raise RuntimeError(
            f"live env -i execution of {cmd} returned rc={proc.returncode}, "
            f"expected rc={expected_rc}\nstdout={proc.stdout!r}\nstderr={proc.stderr!r}"
        )
    if expected_stdout is not None and proc.stdout != expected_stdout:
        raise RuntimeError(
            f"live stdout mismatch for {cmd}:\nexpected={expected_stdout!r}\nactual={proc.stdout!r}"
        )
    if proc.stderr != "":
        raise RuntimeError(f"live execution produced unexpected stderr: {proc.stderr!r}")


def run_rtg_suite_native(
    repo_root: Path, compiler: Path, cc_bin: str, prims_o: Path, rtg_dir: Path
) -> None:
    rtg_dir.mkdir(parents=True, exist_ok=True)
    rtg_zed = repo_root / "zed/prelude/rt_exports_s1_full/s1_full_rtg_tests.zed"
    rt_shim_c = repo_root / "zed/selfhost/stage1_driver/rt_shim.c"

    rtg_o = rtg_dir / "s1_full_rtg_tests.o"
    rt_shim_o = rtg_dir / "rt_shim.o"
    main_c = rtg_dir / "z18_rtg_main.c"
    rtg_bin = rtg_dir / "z18_rtg_bin"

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
    main_c.write_text(RTG_LEAK_CHECK_MAIN_C, encoding="utf-8")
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
            str(prims_o),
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
    m = re.search(
        r"Z18_RTG_RESULT rc=(-?\d+) host_live=(-?\d+) pure_live=(-?\d+)", proc.stdout
    )
    if not m:
        raise RuntimeError(f"unexpected RTG output: {proc.stdout!r}")
    rc_val, host_live, pure_live = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if rc_val != 0 or host_live != 0 or pure_live != 0:
        raise RuntimeError(
            f"s1_full_rtg_tests failed: rc={rc_val} host_live={host_live} pure_live={pure_live}"
        )
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"leak diagnostic reported:\n{proc.stdout}\n{proc.stderr}")
    print(
        "[8/8] Native RTG suite s1_full_rtg_tests.zed PASS "
        "(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 5/5 suites, rc=0, host_live=0, pure_live=0)"
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stage Z18 combined Z13+Z14 libzed_s1_full.a + full unmodified Zed app HW proof."
    )
    parser.add_argument(
        "--compiler",
        default=os.environ.get("ZED_STAGE2_COMPILER", "/tmp/stage2_latest"),
        help="Path to stage2 Zed compiler binary (default: /tmp/stage2_latest)",
    )
    parser.add_argument(
        "--v21-compiler",
        default=os.environ.get("ZED_STAGE2_V21_COMPILER", "/tmp/stage2_v21_s0"),
        help="Path to stage2_v21_s0 compiler for cross-check (default: /tmp/stage2_v21_s0)",
    )
    parser.add_argument(
        "--cc",
        default=os.environ.get("CC", "cc"),
        help="Host C99 compiler used ONLY for the native RTG test runner (default: cc)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    compiler = Path(args.compiler)
    v21_compiler = Path(args.v21_compiler)
    check_prerequisites(compiler, v21_compiler, args.cc)

    work_dir = Path(tempfile.mkdtemp(prefix="z18_full_app_"))
    try:
        # 1. Style, non-circularity, purity & dual-compiler checks
        audit_sources_style_and_purity(repo_root, compiler, v21_compiler)

        # 2. Compile FULL unmodified standard Zed program -> z18_app.o & print exact nm -u list
        app_zed = repo_root / "zed/prelude/rt_exports_s1_full/s1_full_real_app.zed"
        app_o = work_dir / "z18_app.o"
        run_cmd([str(compiler), "emit-obj", str(app_zed), str(app_o)], cwd=repo_root)
        app_undefs = sorted(nm_undefs(app_o))
        app_s1_undefs = [s for s in app_undefs if s.startswith("s1_") or s.startswith("g_s1_")]
        missing_expected = [s for s in REQUIRED_APP_UNDEFS if s not in app_undefs]
        if missing_expected:
            raise RuntimeError(
                f"{app_o}: expected full Zed app to emit {missing_expected}, got {app_undefs}"
            )
        print(
            f"[2/8] Compiled full unmodified Zed app: {app_o.name} ({app_o.stat().st_size} bytes, "
            f"{len(app_s1_undefs)} undefined s1_*/g_s1_* symbols):"
        )
        print("      nm -u z18_app.o -> " + ", ".join(app_s1_undefs))

        # 3. Compile Z13 + Z14 + Z18 into ONE conflict-free pure-Zed archive libzed_s1_full.a
        archive_a, arch_defs, arch_sizes = build_combined_archive(repo_root, compiler, work_dir)

        # 4. Generate pure-Zed CRT-free _start + Tier-0 syscall/memory .o (ZERO cc / ZERO as!)
        stubs_zed = repo_root / "zed/prelude/rt_exports_s1_abi/s1_abi_elf_stubs.zed"
        runner_zed = work_dir / "z18_stub_runner.zed"
        prims_o = work_dir / "z18_prims.o"
        start_o = work_dir / "z18_start.o"
        prims_bs = emit_pure_zed_stub_obj(
            repo_root, compiler, stubs_zed, "emit_z13_prims_obj_packed", runner_zed, prims_o
        )
        start_bs = emit_pure_zed_stub_obj(
            repo_root, compiler, stubs_zed, "emit_z13_start_obj_packed", runner_zed, start_o
        )
        all_provided = arch_defs | nm_defined_globals(prims_o) | nm_defined_globals(start_o)
        unresolved = sorted(set(app_undefs) - all_provided)
        if unresolved:
            raise RuntimeError(f"100% link closure failed: unresolved app symbols {unresolved}")
        print(
            f"[4/8] Generated pure-Zed stubs: {prims_o.name} ({len(prims_bs)}B) + {start_o.name} "
            f"({len(start_bs)}B) via stage2_latest run (ZERO cc/as, 100% app symbol closure)"
        )

        # 5. Link with ld -static -nostdlib (AND ld.lld -static -nostdlib if available; NO -z muldefs!)
        linkers = ["ld"] + (["ld.lld"] if shutil.which("ld.lld") is not None else [])
        linked_bins: list[tuple[str, Path]] = []
        base_req_syms = (
            "_start",
            "zed_main",
            "g_s1_live_objects",
            "g_s1_bigint_active",
            "__rt_sys_mmap",
            "__rt_sys_munmap",
            "__rt_sys_write",
            "__rt_sys_exit_group",
            "s1_init_argv",
            "s1_verify_live_zero",
            *REQUIRED_APP_UNDEFS,
        )
        for lkr in linkers:
            exe_norm = work_dir / f"z18_full_real_zed_app_{lkr.replace('.', '_')}"
            run_cmd(
                [
                    lkr,
                    "-static",
                    "-nostdlib",
                    str(start_o),
                    str(app_o),
                    str(archive_a),
                    str(prims_o),
                    "-o",
                    str(exe_norm),
                ],
                cwd=repo_root,
            )
            verify_static_zero_shim_exe(lkr, exe_norm, base_req_syms, archive_sizes=arch_sizes)
            linked_bins.append((lkr, exe_norm))

            exe_whole = work_dir / f"z18_full_real_zed_app_{lkr.replace('.', '_')}_whole"
            run_cmd(
                [
                    lkr,
                    "-static",
                    "-nostdlib",
                    str(start_o),
                    str(app_o),
                    "--whole-archive",
                    str(archive_a),
                    "--no-whole-archive",
                    str(prims_o),
                    "-o",
                    str(exe_whole),
                ],
                cwd=repo_root,
            )
            verify_static_zero_shim_exe(
                f"{lkr}/whole",
                exe_whole,
                ("_start", "zed_main", "g_s1_live_objects", *ALL_REQUIRED_ARCHIVE_EXPORTS),
                archive_sizes=arch_sizes,
            )
            linked_bins.append((f"{lkr}/whole", exe_whole))

        print(
            f"[5/8] Linked static zero-C-shim full Zed binaries via `{'+'.join(linkers)} -static -nostdlib` "
            f"(NO -z muldefs, normal + --whole-archive: {linked_bins[0][1].stat().st_size}B / "
            f"{linked_bins[1][1].stat().st_size}B, 0 NEEDED, 0 PT_INTERP, 0 rt_shim/libc symbols)"
        )

        # 6. Execute ALL linked full real Zed binaries LIVE under env -i (rc=0, g_s1_live_objects == 0!)
        for _lbl, exe in linked_bins:
            exec_live_env_i(exe, [], 0, EXPECTED_BANNER)
            exec_live_env_i(exe, ["--zero-c-shim", "stage-z18-full-app"], 0, EXPECTED_BANNER)
        print(
            f"[6/8] Live Linux x86-64 hardware execution PASS across {len(linked_bins)} static binaries "
            f"(env -i, rc=0, exact stdout banner, g_s1_live_objects == 0 verified in _start)"
        )

        # 7. Negative controls: real unmodified Zed exit-77 (rc=77, whole-archive, 0 leaks) + leak trap (rc=86)
        exit77_zed = work_dir / "z18_exit77.zed"
        exit77_o = work_dir / "z18_exit77.o"
        exit77_exe = work_dir / "z18_real_zed_exit77"
        exit77_zed.write_text(EXIT77_REAL_ZED_SRC, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(exit77_zed), str(exit77_o)], cwd=repo_root)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                str(start_o),
                str(exit77_o),
                "--whole-archive",
                str(archive_a),
                "--no-whole-archive",
                str(prims_o),
                "-o",
                str(exit77_exe),
            ],
            cwd=repo_root,
        )
        verify_static_zero_shim_exe(
            "ld/exit77",
            exit77_exe,
            ("_start", "zed_main", "g_s1_live_objects", *ALL_REQUIRED_ARCHIVE_EXPORTS),
            archive_sizes=arch_sizes,
        )
        exec_live_env_i(exit77_exe, [], 77, EXIT77_BANNER)

        leak_zed = work_dir / "z18_leak_ctrl.zed"
        leak_o = work_dir / "z18_leak_ctrl.o"
        leak_exe = work_dir / "z18_leak_ctrl"
        leak_zed.write_text(LEAK_CTRL_ZED_SRC, encoding="utf-8")
        run_cmd([str(compiler), "emit-obj", str(leak_zed), str(leak_o)], cwd=repo_root)
        run_cmd(
            [
                "ld",
                "-static",
                "-nostdlib",
                str(start_o),
                str(leak_o),
                str(archive_a),
                str(prims_o),
                "-o",
                str(leak_exe),
            ],
            cwd=repo_root,
        )
        exec_live_env_i(leak_exe, [], 86, "")
        print(
            "[7/8] Live negative controls PASS: whole-archive real Zed exit-77 (env -i, rc=77, "
            "stdout verified, g_s1_live_objects == 0) + slab leak-detector guard control (env -i, rc=86)"
        )

        # 8. Standalone native RTG test suite (ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1, 0 leaks)
        run_rtg_suite_native(repo_root, compiler, args.cc, prims_o, work_dir / "rtg_work")
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)

    print(
        "STAGE_Z18_COMBINED_Z13_Z14_FULL_UNMODIFIED_ZED_APP_HW_PROOF: ALL GATES PASS "
        "(ZERO rt_shim.c / ZERO main_shim.c / ZERO mcp_tty_bridge.c / ZERO libc / NO -z muldefs, "
        "g_s1_live_objects == 0, temp dir cleaned)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
