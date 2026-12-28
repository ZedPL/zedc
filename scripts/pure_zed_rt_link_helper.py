#!/usr/bin/env python3
"""Shared Pure-Zed Static ELF64 Runtime Builder & Linker Helper (Zero-C-Shim, Zero-GCC).

Resolves or auto-builds `libzed_rt_pure_full.a + z20a_start.o` (via `stage_z20d_zero_c_shim_cutover_gate`)
or staged `libzed_rt_pure.a + zed_start.o`, and links Zed `.o` objects directly via
`ld.lld -static -nostdlib --build-id=none -e _start` with ZERO C shims, ZERO libc, and ZERO `gcc`.
"""

from __future__ import annotations

import argparse
import os
import shutil
import stat
import subprocess
import sys
from pathlib import Path
from typing import Sequence

FORBIDDEN_LINKERS = frozenset({"cc", "gcc", "clang", "c++", "g++", "clang++", "tcc"})
MMAP_WRAP_FLAGS: tuple[str, str] = ("--wrap=__rt_sys_mmap", "--wrap=__rt_sys_munmap")
REQUIRED_MMAP_WRAP_SYMS: tuple[str, str] = ("__wrap___rt_sys_mmap", "__wrap___rt_sys_munmap")
_ARCHIVE_WRAP_CACHE: dict[tuple[str, int, int], bool] = {}


def archive_has_mmap_wrappers(rt_archive: Path) -> bool:
    """Return True iff `rt_archive` defines both `__wrap___rt_sys_mmap` and `__wrap___rt_sys_munmap`."""
    try:
        resolved = rt_archive.resolve()
        st = resolved.stat()
    except OSError:
        return False
    key = (str(resolved), st.st_mtime_ns, st.st_size)
    cached = _ARCHIVE_WRAP_CACHE.get(key)
    if cached is not None:
        return cached
    nm_bin = shutil.which("nm") or shutil.which("llvm-nm")
    if not nm_bin:
        return False
    proc = subprocess.run(
        [nm_bin, "-g", "--defined-only", str(resolved)],
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return False
    defs = {
        parts[2]
        for line in proc.stdout.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    }
    has_both = all(sym in defs for sym in REQUIRED_MMAP_WRAP_SYMS)
    _ARCHIVE_WRAP_CACHE[key] = has_both
    return has_both


def is_valid_ar_archive(path: Path) -> bool:
    try:
        if not path.is_file() or path.stat().st_size < 1024:
            return False
        with path.open("rb") as fh:
            return fh.read(8) == b"!<arch>\n"
    except OSError:
        return False


def is_valid_elf_obj(path: Path) -> bool:
    try:
        if not path.is_file() or path.stat().st_size < 64:
            return False
        with path.open("rb") as fh:
            return fh.read(4) == b"\x7fELF"
    except OSError:
        return False


def resolve_ld_lld(override: str | None = None) -> str:
    """Resolve `ld.lld` (or fallback `ld`), failing closed on C compilers."""
    cands: list[str] = []
    if override:
        cands.append(override)
    env_ld = os.environ.get("ZED_LD")
    if env_ld:
        cands.append(env_ld)
    cands.extend(["ld.lld", "ld"])
    for cand in cands:
        base = Path(cand).name.lower()
        if base in FORBIDDEN_LINKERS:
            raise RuntimeError(f"Pure-Zed static link forbids C compiler as linker: {cand}")
        found = cand if (Path(cand).is_file() and os.access(cand, os.X_OK)) else shutil.which(cand)
        if found:
            return found
    raise RuntimeError("No pure static ELF linker found on PATH (expected `ld.lld` or `ld`)")


def find_existing_pure_rt(
    repo_root: Path,
    compiler: Path,
    *,
    rt_archive: Path | None = None,
    start_obj: Path | None = None,
) -> tuple[Path | None, Path | None]:
    """Locate an already-built `(libzed_rt_pure_full.a|libzed_rt_pure.a, z20a_start.o|zed_start.o)`."""
    if rt_archive is not None and not is_valid_ar_archive(rt_archive):
        raise RuntimeError(f"Specified pure RT archive is missing or invalid: {rt_archive}")
    if start_obj is not None and not is_valid_elf_obj(start_obj):
        raise RuntimeError(f"Specified pure startup object is missing or invalid: {start_obj}")

    arc_cands: list[Path] = []
    if rt_archive is not None:
        arc_cands.append(rt_archive)
    else:
        for env_key in ("ZED_RT_PURE_ARCHIVE", "ZED_PURE_RT_ARCHIVE"):
            val = os.environ.get(env_key)
            if val:
                arc_cands.append(Path(val))
        if start_obj is not None:
            arc_cands.extend(
                [
                    start_obj.parent / "libzed_rt_pure_full.a",
                    start_obj.parent / "libzed_rt_pure.a",
                ]
            )
        for base_dir in (
            compiler.parent.parent / "lib" / "zed" / "rt",
            compiler.parent,
            repo_root / "lib" / "zed" / "rt",
        ):
            arc_cands.extend(
                [
                    base_dir / "libzed_rt_pure_full.a",
                    base_dir / "libzed_rt_pure.a",
                ]
            )

    resolved_arc = next((p.resolve() for p in arc_cands if is_valid_ar_archive(p)), None)
    if resolved_arc is None:
        return None, start_obj.resolve() if start_obj is not None else None

    st_cands: list[Path] = []
    if start_obj is not None:
        st_cands.append(start_obj)
    else:
        env_st = os.environ.get("ZED_START_OBJ")
        if env_st:
            st_cands.append(Path(env_st))
        st_cands.extend(
            [
                resolved_arc.parent / "z20a_start.o",
                resolved_arc.parent / "zed_start.o",
                compiler.parent.parent / "lib" / "zed" / "rt" / "z20a_start.o",
                compiler.parent.parent / "lib" / "zed" / "rt" / "zed_start.o",
            ]
        )
    resolved_st = next((p.resolve() for p in st_cands if is_valid_elf_obj(p)), None)
    return resolved_arc, resolved_st


def resolve_or_build_pure_rt(
    repo_root: Path,
    compiler: Path,
    work_dir: Path,
    *,
    rt_archive: Path | None = None,
    start_obj: Path | None = None,
    jobs: int = 4,
    json_mode: bool = True,
    valgrind_slab: bool = False,
) -> tuple[Path, Path]:
    """Return `(libzed_rt_pure_full.a|libzed_rt_pure_valgrind.a, z20a_start.o)`, auto-building if needed."""
    if not valgrind_slab or rt_archive is not None:
        arc, st = find_existing_pure_rt(
            repo_root, compiler, rt_archive=rt_archive, start_obj=start_obj
        )
        if arc is not None and st is not None:
            return arc, st
        if rt_archive is not None or start_obj is not None:
            raise RuntimeError(
                f"Incomplete explicit pure-Zed runtime paths: archive={arc or rt_archive} start={st or start_obj}"
            )

    scripts_dir = repo_root / "scripts"
    if str(scripts_dir) not in sys.path:
        sys.path.insert(0, str(scripts_dir))
    import stage_z20d_zero_c_shim_cutover_gate as z20d  # noqa: E402

    rt_dir = work_dir / ("pure_rt_z20d_valgrind" if valgrind_slab else "pure_rt_z20d")
    rt_dir.mkdir(parents=True, exist_ok=True)
    built_arc, built_st, _, _ = z20d.build_full_unified_archive(
        repo_root,
        compiler,
        rt_dir,
        jobs=max(1, jobs),
        json_mode=json_mode,
        valgrind_slab=valgrind_slab,
    )
    return built_arc.resolve(), built_st.resolve()


def link_pure_zed_static_elf(
    obj_paths: Sequence[Path],
    out_exe: Path,
    rt_archive: Path,
    start_obj: Path,
    *,
    ld_bin: str | None = None,
    extra_flags: Sequence[str] = (),
    wrap_mmap: bool | None = None,
    cwd: Path | None = None,
    timeout: float = 60.0,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    """Link object file(s) statically via `ld.lld -static -nostdlib` (ZERO gcc, ZERO libc).

    Automatically passes `--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap` whenever `rt_archive`
    exports the slab backing-buffer pool wrappers (unless `wrap_mmap=False`).
    """
    ld = resolve_ld_lld(ld_bin)
    use_wrap = archive_has_mmap_wrappers(rt_archive) if wrap_mmap is None else wrap_mmap
    if wrap_mmap is True and not archive_has_mmap_wrappers(rt_archive):
        raise RuntimeError(
            f"pure-Zed static link requested --wrap=__rt_sys_mmap/--wrap=__rt_sys_munmap, "
            f"but {rt_archive} is missing {REQUIRED_MMAP_WRAP_SYMS}"
        )
    cmd = [
        ld,
        "-static",
        "-nostdlib",
        "--build-id=none",
        "-e",
        "_start",
    ]
    if use_wrap:
        cmd.extend(MMAP_WRAP_FLAGS)
    cmd.extend(
        [
            str(start_obj),
            *(str(p) for p in obj_paths),
            "--start-group",
            str(rt_archive),
            "--end-group",
            *extra_flags,
            "-o",
            str(out_exe),
        ]
    )
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode == 0 and out_exe.is_file():
        out_exe.chmod(out_exe.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    elif check:
        raise RuntimeError(
            f"pure-Zed static link failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


def normalize_entry_symbols(obj_path: Path, fn_names: Sequence[str] = ("zed_main",)) -> None:
    """Normalize `zed$entry$<fn>` -> `<fn>` via `objcopy` when `emit-obj` mangles entrypoints."""
    nm_bin = shutil.which("nm") or shutil.which("llvm-nm")
    oc_bin = shutil.which("objcopy") or shutil.which("llvm-objcopy")
    if not nm_bin or not oc_bin:
        return
    p = subprocess.run([nm_bin, "-g", "--defined-only", str(obj_path)], text=True, capture_output=True)
    if p.returncode != 0:
        return
    defs = {
        parts[2]
        for line in p.stdout.splitlines()
        if len(parts := line.split()) >= 3 and parts[1] in {"T", "D", "R", "B", "W"}
    }
    redefs: list[str] = []
    for fn in fn_names:
        pref = f"zed$entry${fn}"
        if pref in defs and fn not in defs:
            redefs.extend(["--redefine-sym", f"{pref}={fn}"])
    if redefs:
        subprocess.run([oc_bin, *redefs, str(obj_path)], check=True, text=True, capture_output=True)


def run_pure_zed_rtg(
    repo_root: Path,
    compiler: Path,
    rtg_zed: Path,
    work_dir: Path,
    rt_archive: Path,
    start_obj: Path,
    *,
    extra_objs: Sequence[Path] = (),
    ld_bin: str | None = None,
    emit_env: dict[str, str] | None = None,
    tag: str = "rtg",
    timeout: float = 120.0,
) -> subprocess.CompletedProcess[str]:
    """Compile, statically link via `ld.lld -static -nostdlib`, and execute an RTG `.zed` suite 0-leak."""
    work_dir.mkdir(parents=True, exist_ok=True)
    rtg_o = work_dir / f"{tag}.o"
    rtg_bin = work_dir / f"{tag}_bin"
    env_e = dict(emit_env if emit_env is not None else os.environ)
    env_e.pop("ZED_S1_VERIFY_LIVE_ZERO", None)
    p_emit = subprocess.run(
        [str(compiler), "emit-obj", str(rtg_zed), str(rtg_o)],
        cwd=str(repo_root),
        env=env_e,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if p_emit.returncode != 0 or not rtg_o.is_file() or rtg_o.stat().st_size == 0:
        raise RuntimeError(
            f"emit-obj failed (rc={p_emit.returncode}) on {rtg_zed}:\n"
            f"stdout:\n{p_emit.stdout}\nstderr:\n{p_emit.stderr}"
        )
    normalize_entry_symbols(rtg_o, ("zed_main",))
    link_pure_zed_static_elf(
        [rtg_o, *extra_objs],
        rtg_bin,
        rt_archive,
        start_obj,
        ld_bin=ld_bin,
        cwd=repo_root,
        timeout=min(timeout, 60.0),
        check=True,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    proc = subprocess.run(
        [str(rtg_bin)],
        cwd=str(repo_root),
        env=strict_env,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"pure-Zed RTG {rtg_zed.name} failed (rc={proc.returncode})\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    if "leak" in (proc.stdout + proc.stderr).lower():
        raise RuntimeError(f"pure-Zed RTG {rtg_zed.name} reported leak:\n{proc.stdout}\n{proc.stderr}")
    return proc


def emit_bytes_via_pure_zed(
    repo_root: Path,
    compiler: Path,
    src_zed: Path,
    fn_names: Sequence[str],
    work_dir: Path,
    rt_archive: Path,
    start_obj: Path,
    *,
    run_zed_main_first: bool = False,
    ld_bin: str | None = None,
    tag: str = "emit",
    timeout: float = 120.0,
) -> list[bytes]:
    """Compile `src_zed`, link a pure-Zed hex-dumper via `ld.lld -static -nostdlib`, return byte arrays."""
    work_dir.mkdir(parents=True, exist_ok=True)
    src_o = work_dir / f"{tag}_src.o"
    drv_zed = work_dir / f"{tag}_drv.zed"
    drv_o = work_dir / f"{tag}_drv.o"
    drv_bin = work_dir / f"{tag}_drv_bin"
    env_e = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    p_emit = subprocess.run(
        [str(compiler), "emit-obj", str(src_zed), str(src_o)],
        cwd=str(repo_root),
        env=env_e,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if p_emit.returncode != 0 or not src_o.is_file() or src_o.stat().st_size == 0:
        raise RuntimeError(
            f"emit-obj failed (rc={p_emit.returncode}) on {src_zed}:\n"
            f"stdout:\n{p_emit.stdout}\nstderr:\n{p_emit.stderr}"
        )
    normalize_entry_symbols(src_o, fn_names)
    # Rename target `zed_main` (if present) so the pure-Zed dumper can define `main()` cleanly.
    nm_bin = shutil.which("nm") or shutil.which("llvm-nm")
    oc_bin = shutil.which("objcopy") or shutil.which("llvm-objcopy")
    if nm_bin and oc_bin:
        nm_out = subprocess.run([nm_bin, "-g", "--defined-only", str(src_o)], text=True, capture_output=True).stdout
        defs = {parts[2] for ln in nm_out.splitlines() if len(parts := ln.split()) >= 3}
        redefs: list[str] = []
        if "zed_main" in defs:
            redefs.extend(["--redefine-sym", "zed_main=__zed_target_main"])
        elif "zed$entry$zed_main" in defs:
            redefs.extend(["--redefine-sym", "zed$entry$zed_main=__zed_target_main"])
        if redefs:
            subprocess.run([oc_bin, *redefs, str(src_o)], check=True, text=True, capture_output=True)

    decls: list[str] = []
    if run_zed_main_first:
        decls.append('@foreign("c", "__zed_target_main")\nlocal target_main: () -> int;')
    for idx, fn in enumerate(fn_names):
        decls.append(f'@foreign("c", "{fn}")\nlocal emit_fn_{idx}: () -> [int];')
    body_lines: list[str] = []
    if run_zed_main_first:
        body_lines.append("    rc0 = target_main();\n    if rc0 != 0 { return rc0; }")
    for idx in range(len(fn_names)):
        body_lines.append(f"    r{idx} = dump_hex(emit_fn_{idx}());\n    if r{idx} != 0 {{ return r{idx}; }}")
    drv_src = (
        "PortCaps = [];\n\n"
        + "\n\n".join(decls)
        + """

local dump_hex(xs: [int]) -> int {
    n = xs.len;
    if n <= 0 { return 4; }
    hex = "0123456789abcdef";
    bad_cnt = loop i {
        initial .bad = 0;
        while i < n;
        v = xs[i] else #outOfBounds -> -1;
        bad' = if v < 0 || v > 255 {
            1
        } else {
            hi = shr(v, 4);
            lo = bitAnd(v, 15);
            _w = writeStdout(hex.slice(hi, hi + 1) ++ hex.slice(lo, lo + 1));
            bad
        };
    }.bad;
    if bad_cnt != 0 { return 6; }
    _nl = writeStdout("\\n");
    0
}

main() -> int {
"""
        + "\n".join(body_lines)
        + '\n    _ok = writeStdout("PURE_EMIT_OK live=0\\n");\n    0\n}\n'
    )
    drv_zed.write_text(drv_src, encoding="utf-8")
    p_drv = subprocess.run(
        [str(compiler), "emit-obj", str(drv_zed), str(drv_o)],
        cwd=str(repo_root),
        env=env_e,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if p_drv.returncode != 0 or not drv_o.is_file():
        raise RuntimeError(f"pure dumper emit-obj failed: {p_drv.stdout}\n{p_drv.stderr}")
    link_pure_zed_static_elf(
        [drv_o, src_o],
        drv_bin,
        rt_archive,
        start_obj,
        ld_bin=ld_bin,
        cwd=repo_root,
        timeout=min(timeout, 60.0),
        check=True,
    )
    strict_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
    proc = subprocess.run(
        [str(drv_bin)],
        cwd=str(repo_root),
        env=strict_env,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"pure-Zed emitter {src_zed.name} failed (rc={proc.returncode}):\n"
            f"stdout:\n{proc.stdout[:500]}\nstderr:\n{proc.stderr}"
        )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) < len(fn_names) + 1 or "PURE_EMIT_OK" not in lines[-1]:
        raise RuntimeError(f"unexpected pure emitter output ({len(lines)} lines): {lines[-3:]!r}")
    hex_lines = lines[-(len(fn_names) + 1) : -1]
    return [bytes.fromhex(h) for h in hex_lines]


def emit_and_link_zed_pure(
    repo_root: Path,
    compiler: Path,
    zed_src: Path,
    out_exe: Path,
    work_dir: Path,
    rt_archive: Path,
    start_obj: Path,
    *,
    ld_bin: str | None = None,
    cwd: Path | None = None,
    timeout: float = 120.0,
) -> Path:
    """Compile a `.zed` file via `<compiler> emit-obj` and link statically via `ld.lld -static -nostdlib`."""
    obj_path = work_dir / f"{out_exe.stem}.o"
    emit_env = {k: v for k, v in os.environ.items() if k != "ZED_S1_VERIFY_LIVE_ZERO"}
    p_emit = subprocess.run(
        [str(compiler), "emit-obj", str(zed_src), str(obj_path)],
        cwd=str(cwd or repo_root),
        env=emit_env,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if p_emit.returncode != 0 or not obj_path.is_file() or obj_path.stat().st_size == 0:
        raise RuntimeError(
            f"emit-obj failed (rc={p_emit.returncode}) on {zed_src}:\n"
            f"stdout:\n{p_emit.stdout}\nstderr:\n{p_emit.stderr}"
        )
    normalize_entry_symbols(obj_path, ("zed_main",))
    link_pure_zed_static_elf(
        [obj_path],
        out_exe,
        rt_archive,
        start_obj,
        ld_bin=ld_bin,
        cwd=cwd or repo_root,
        timeout=min(timeout, 60.0),
        check=True,
    )
    return out_exe


def _cli(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Pure-Zed Zero-C-Shim static RT builder & linker helper")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_b = sub.add_parser("build-rt", help="Resolve or build libzed_rt_pure_full.a + z20a_start.o")
    p_b.add_argument("--compiler", required=True, help="Path to Zed compiler binary")
    p_b.add_argument("--out-dir", required=True, help="Output directory for archive and start object")
    p_b.add_argument("--jobs", type=int, default=4, help="Parallel emit-obj workers")
    p_b.add_argument(
        "--valgrind-slab",
        action="store_true",
        help="Build opt-in Valgrind Memcheck slab archive (libzed_rt_pure_valgrind.a)",
    )

    p_l = sub.add_parser("link", help="Link object(s) via ld.lld -static -nostdlib")
    p_l.add_argument("--rt-archive", required=True)
    p_l.add_argument("--start-obj", required=True)
    p_l.add_argument("--out", required=True)
    p_l.add_argument("--ld", default=None)
    p_l.add_argument(
        "--no-wrap-mmap",
        action="store_true",
        help="Disable automatic --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap slab pool interposition",
    )
    p_l.add_argument("objs", nargs="+")

    args = ap.parse_args(argv)
    repo_root = Path(__file__).resolve().parent.parent

    if args.cmd == "build-rt":
        out_dir = Path(args.out_dir).resolve()
        out_dir.mkdir(parents=True, exist_ok=True)
        arc, st = resolve_or_build_pure_rt(
            repo_root,
            Path(args.compiler).resolve(),
            out_dir,
            jobs=args.jobs,
            json_mode=True,
            valgrind_slab=bool(args.valgrind_slab),
        )
        dst_arc = out_dir / (
            "libzed_rt_pure_valgrind.a" if args.valgrind_slab else "libzed_rt_pure_full.a"
        )
        dst_st = out_dir / "z20a_start.o"
        if arc.resolve() != dst_arc.resolve():
            shutil.copy2(arc, dst_arc)
        if st.resolve() != dst_st.resolve():
            shutil.copy2(st, dst_st)
        print(f"{dst_arc}\n{dst_st}")
        return 0

    if args.cmd == "link":
        link_pure_zed_static_elf(
            [Path(o) for o in args.objs],
            Path(args.out),
            Path(args.rt_archive),
            Path(args.start_obj),
            ld_bin=args.ld,
            wrap_mmap=(False if args.no_wrap_mmap else None),
            check=True,
        )
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(_cli())
