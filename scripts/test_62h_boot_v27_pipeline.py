#!/usr/bin/env python3
"""Unit & fail-closed negative-control verification suite (`agy62h`) for
`scripts/run_boot_v27_zero_c_shim_release_pipeline.py`.

Verifies:
  1. CLI argument parsing, `--help`, missing/invalid args, forbidden `--out-dir` (`bin/`,
     `bin/lib/`), forbidden `--ld` (`gcc`/`cc`/`clang`), and forbidden linker token rejection.
  2. Stage 1 legacy C-shim absence guard (fail-closed when any shim file exists, opt-in
     `--allow-shim-present` for pre-deletion test, clean pass when 0 legacy shims exist).
  3. Complete 6-stage `--dry-run` JSON plan validation (0 C compiler invocations, `ld.lld
     -static -nostdlib`, `lib/zed/backends/` non-`bin/lib` layout, all 4 `bins/*/main.zed`
     entrypoints, all 12 `ZABI v1` plugin stems, strict zero-leak env).
  4. Real `ld.lld -static -nostdlib` ELF64 static binary audit (`0 NEEDED`, `0 PT_INTERP`,
     `0` undefs, required runtime symbols, `objdump -d` markers) + negative controls (dynamic
     ELF with `NEEDED`/`PT_INTERP`, forbidden `malloc`/`rt_shim` symbol, missing
     `s1_verify_live_zero`, leaked legacy host-only compiler error bytes, symlink rejection).
  5. Byte-identical `sha256(s3.o) == sha256(s4.o)` (and `s3 == s4`) fixpoint equality assertion
     + negative controls (single-byte diff, length diff, linked exe mismatch, empty file).
  6. `readelf -r -W` Perceus RC/box relocation parser (single `.o` + multi-member `.a` archive)
     and `compute_rc_reloc_delta` delta/percentage/member-diff telemetry.
  7. 4-binary tree-shaking size delta (`size(zedc) < size(zedc-cross)`) + negative controls
     (`zedc == zedc-cross`, `zedc > zedc-cross`, `zedc.o >= zedc-cross.o`) + `nm` symbol
     separation (including negative controls for `kintex7`/`stage1_driver`/`dispatch_zedi_repl`).
  8. 4-binary live CLI disjointness & zero-leak checks (`ZED_S1_VERIFY_LIVE_ZERO=1
     ZED_RT_STRICT=1`, `zedc --help` NO `--target`, `zedc-cross --help` HAS `--target`,
     ZERO legacy host-only compiler error) + negative controls for every failure mode including `rc=86`.
  9. Stage 6 real `ld.lld -shared -nostdlib` 12 `ZABI v1` `.so` plugin audit + negative controls
     (`bin/lib/` layout violation, missing plugin, extra/missing dynamic export, bad magic).
"""

from __future__ import annotations

import json
import os
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import run_boot_v27_zero_c_shim_release_pipeline as pipe  # noqa: E402

PIPELINE_SCRIPT = SCRIPT_DIR / "run_boot_v27_zero_c_shim_release_pipeline.py"


def _pad_to(buf: bytearray, align: int) -> None:
    rem = len(buf) % align
    if rem:
        buf.extend(b"\x00" * (align - rem))


def build_synthetic_elf64_rel_obj(
    out_obj: Path,
    *,
    func_syms: list[tuple[str, bytes]],
    rodata_syms: list[tuple[str, bytes]] | None = None,
    bss_syms: list[tuple[str, int]] | None = None,
) -> Path:
    """Emit a minimal valid ELF64 x86-64 ET_REL `.o` file in pure Python (0 C compiler, 0 `as`)."""
    rodata_syms = rodata_syms or []
    bss_syms = bss_syms or []

    text = bytearray()
    rodata = bytearray()
    bss_size = 0
    # (name, st_info, st_shndx, st_value, st_size)
    gsyms: list[tuple[str, int, int, int, int]] = []

    for name, code in func_syms:
        _pad_to(text, 16)
        off = len(text)
        text.extend(code)
        gsyms.append((name, (1 << 4) | 2, 1, off, len(code)))  # STB_GLOBAL | STT_FUNC

    for name, data in rodata_syms:
        _pad_to(rodata, 16)
        off = len(rodata)
        rodata.extend(data)
        gsyms.append((name, (1 << 4) | 1, 2, off, len(data)))  # STB_GLOBAL | STT_OBJECT

    for name, sz in bss_syms:
        if bss_size % 8:
            bss_size += 8 - (bss_size % 8)
        off = bss_size
        bss_size += sz
        gsyms.append((name, (1 << 4) | 1, 3, off, sz))

    if not rodata:
        rodata.extend(b"\x00" * 16)
    if bss_size == 0:
        bss_size = 16

    symtab = bytearray()
    symtab.extend(struct.pack("<IBBHQQ", 0, 0, 0, 0, 0, 0))  # STN_UNDEF
    strtab = bytearray(b"\x00")
    for name, info, shndx, val, sz in gsyms:
        noff = len(strtab)
        strtab.extend(name.encode("ascii") + b"\x00")
        symtab.extend(struct.pack("<IBBHQQ", noff, info, 0, shndx, val, sz))

    shnames = ("", ".text", ".rodata", ".bss", ".symtab", ".strtab", ".shstrtab", ".note.GNU-stack")
    shstrtab = bytearray()
    sh_offs: list[int] = []
    for nm in shnames:
        sh_offs.append(len(shstrtab))
        shstrtab.extend(nm.encode("ascii") + b"\x00")

    body = bytearray(64)
    _pad_to(body, 16)
    text_off = len(body)
    body.extend(text)
    _pad_to(body, 16)
    ro_off = len(body)
    body.extend(rodata)
    _pad_to(body, 8)
    sym_off = len(body)
    body.extend(symtab)
    str_off = len(body)
    body.extend(strtab)
    shstr_off = len(body)
    body.extend(shstrtab)
    _pad_to(body, 8)
    sh_off = len(body)

    # ELF64 header: ET_REL=1, EM_X86_64=62, 8 section headers, shstrndx=6
    body[:64] = struct.pack(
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
        len(shnames),
        6,
    )

    def shdr(noff: int, typ: int, flg: int, off: int, sz: int, lnk: int, inf: int, alg: int, esz: int) -> bytes:
        return struct.pack("<IIQQQQIIQQ", noff, typ, flg, 0, off, sz, lnk, inf, alg, esz)

    body.extend(shdr(sh_offs[0], 0, 0, 0, 0, 0, 0, 0, 0))
    body.extend(shdr(sh_offs[1], 1, 6, text_off, len(text), 0, 0, 16, 0))
    body.extend(shdr(sh_offs[2], 1, 2, ro_off, len(rodata), 0, 0, 16, 0))
    body.extend(shdr(sh_offs[3], 8, 3, ro_off + len(rodata), bss_size, 0, 0, 16, 0))
    body.extend(shdr(sh_offs[4], 2, 0, sym_off, len(symtab), 5, 1, 8, 24))
    body.extend(shdr(sh_offs[5], 3, 0, str_off, len(strtab), 0, 0, 1, 0))
    body.extend(shdr(sh_offs[6], 3, 0, shstr_off, len(shstrtab), 0, 0, 1, 0))
    body.extend(shdr(sh_offs[7], 1, 0, sh_off, 0, 0, 0, 1, 0))

    out_obj.write_bytes(bytes(body))
    return out_obj


def build_synthetic_static_zero_shim_exe(
    work_dir: Path,
    name: str,
    *,
    include_verify_live_zero: bool = True,
    extra_func_syms: list[tuple[str, bytes]] | None = None,
    extra_rodata_syms: list[tuple[str, bytes]] | None = None,
) -> Path:
    """Link a real static ELF64 x86-64 executable via `ld.lld -static -nostdlib` (0 libc)."""
    # `_start`: mov eax, 0xe7 (SYS_exit_group); xor edi, edi; syscall
    # plus a relative-call stub layout; we make `_start` contain `$0xe7` + `syscall`,
    # and include `s1_verify_live_zero` symbol & call target so `objdump -d` sees `<s1_verify_live_zero>`.
    # Wait: to guarantee `<s1_verify_live_zero>` appears in `objdump -d`, defining `s1_verify_live_zero`
    # as a function prints `0000000000201xxx <s1_verify_live_zero>:` right in `objdump -d`!
    start_code = bytes([0xB8, 0xE7, 0x00, 0x00, 0x00, 0x31, 0xFF, 0x0F, 0x05])  # mov $0xe7,%eax; xor %edi,%edi; syscall
    ret_zero = bytes([0x31, 0xC0, 0xC3])  # xor %eax,%eax; ret
    funcs: list[tuple[str, bytes]] = [
        ("_start", start_code),
        ("zed_main", ret_zero),
        ("s1_init_argv", ret_zero),
        ("s1_int_return_main", ret_zero),
    ]
    bss: list[tuple[str, int]] = []
    if include_verify_live_zero:
        funcs.append(("s1_verify_live_zero", ret_zero))
        bss.append(("g_s1_live_objects", 8))
    if extra_func_syms:
        funcs.extend(extra_func_syms)

    obj = build_synthetic_elf64_rel_obj(
        work_dir / f"{name}.o",
        func_syms=funcs,
        rodata_syms=extra_rodata_syms,
        bss_syms=bss,
    )
    exe = work_dir / name
    proc = subprocess.run(
        ["ld.lld", "-static", "-nostdlib", "--build-id=none", "-e", "_start", str(obj), "-o", str(exe)],
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"ld.lld failed: {proc.stderr}")
    exe.chmod(0o755)
    return exe


def build_synthetic_zabi_plugin_so(
    out_so: Path,
    stem: str,
    work_dir: Path,
    *,
    include_magic: bool = True,
    exports: tuple[str, ...] = pipe.ZABI_V1_REQUIRED_EXPORTS,
    extra_funcs: list[str] | None = None,
) -> Path:
    """Link a real pure-ELF64 `.so` plugin via `ld.lld -shared -nostdlib` (0 C compiler, 0 NEEDED)."""
    ret_zero = bytes([0x31, 0xC0, 0xC3])
    manifest_bytes = (pipe.ZABI_V1_MANIFEST_MAGIC if include_magic else b"BAD_MAGC") + (b"\x00" * 120)
    funcs: list[tuple[str, bytes]] = [
        ("__zed_zabi_v1_init", ret_zero),
        ("__zed_zabi_v1_dispatch", ret_zero),
    ]
    for ef in extra_funcs or []:
        funcs.append((ef, ret_zero))
    rodata = [("__zed_zabi_v1_manifest", manifest_bytes)]

    obj = build_synthetic_elf64_rel_obj(
        work_dir / f"{stem}_synth.o",
        func_syms=funcs,
        rodata_syms=rodata,
    )
    vmap = work_dir / f"{stem}.map"
    exp_lines = "\n".join(f"    {sym};" for sym in exports)
    vmap.write_text(f"{{\n  global:\n{exp_lines}\n  local:\n    *;\n}};\n", encoding="utf-8")

    out_so.parent.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(
        [
            "ld.lld",
            "-shared",
            "-nostdlib",
            "--build-id=none",
            "-soname",
            f"{stem}.so",
            f"--version-script={vmap}",
            str(obj),
            "-o",
            str(out_so),
        ],
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"ld.lld -shared failed for {stem}: {proc.stderr}")
    out_so.chmod(0o755)
    return out_so


def write_mock_4bins(
    bin_dir: Path,
    *,
    zedc_help_extra: str = "",
    zedc_target_stderr: str = "error: unrecognized option '--target'\n",
    zedc_version: str = "zedc 0.9.1 (host-only static x86_64-linux)\n",
    cross_help_override: str | None = None,
    cross_search_dirs: list[str] | None = None,
    zedi_help_extra: str = "",
    zedi_rc_override: int | None = None,
    zedsh_help_extra: str = "",
    zedsh_help_override: str | None = None,
) -> None:
    """Create 4 executable Python CLI stubs mimicking standalone `zedc`, `zedc-cross`, `zedi`, `zedsh`."""
    bin_dir.mkdir(parents=True, exist_ok=True)
    dirs_json = json.dumps(
        cross_search_dirs if cross_search_dirs is not None else ["/opt/zed/lib/zed/backends"]
    )
    zedc_help = (
        "zedc 0.9.1 (host-only static x86_64-linux)\n"
        "Options:\n  -o, --output <path>\n  --zero-c-shim\n  -h, --help\n  -V, --version\n"
        + zedc_help_extra
    )
    cross_help = (
        cross_help_override
        if cross_help_override is not None
        else (
            "zedc-cross 0.9.1 (cross-dynlib x86_64-linux)\n"
            "Cross-Compiler Options:\n"
            "  --target <triple>\n  --backend-dir <dir>\n  --list-backends [--json]\n"
            "  --part <device>\n  --emit <kind>\n"
        )
    )
    zedi_help = (
        "zedi 0.9.1 — Zed REPL\nOptions:\n  -e, --eval <CODE>\n  --batch\n  -h, --help\n"
        + zedi_help_extra
    )
    zedsh_help = (
        zedsh_help_override
        if zedsh_help_override is not None
        else (
            "zedsh 0.9.1 — Zed shell\nOptions:\n  -c <CODE>\n  -l, --login\n  -h, --help\n"
            + zedsh_help_extra
        )
    )

    env_guard = (
        'import json, os, sys\n'
        'assert os.environ.get("ZED_S1_VERIFY_LIVE_ZERO") == "1", "missing ZED_S1_VERIFY_LIVE_ZERO"\n'
        'assert os.environ.get("ZED_RT_STRICT") == "1", "missing ZED_RT_STRICT"\n'
        'args = sys.argv[1:]\n'
    )

    scripts = {
        "zedc": (
            f"#!/usr/bin/env python3\n{env_guard}"
            f"if args == ['--version']: sys.stdout.write({zedc_version!r}); sys.exit(0)\n"
            f"if args == ['--help']: sys.stdout.write({zedc_help!r}); sys.exit(0)\n"
            f"if '--target' in args: sys.stderr.write({zedc_target_stderr!r}); sys.exit(2)\n"
            "sys.exit(1)\n"
        ),
        "zedc-cross": (
            f"#!/usr/bin/env python3\n{env_guard}"
            "if args == ['--version']: sys.stdout.write('zedc-cross 0.9.1 (cross-dynlib x86_64-linux)\\n'); sys.exit(0)\n"
            f"if args == ['--help']: sys.stdout.write({cross_help!r}); sys.exit(0)\n"
            f"if args == ['--list-backends', '--json']:\n"
            f"    payload = {{\n"
            f"        'schema': 'zedc_cross.backends.v1',\n"
            f"        'search_dirs': {dirs_json},\n"
            f"        'be_libs': [{{'stem': s}} for s in {list(pipe.CANONICAL_BE_STEMS)!r}],\n"
            f"        'os_libs': [{{'stem': s}} for s in {list(pipe.CANONICAL_OS_STEMS)!r}],\n"
            f"        'targets': [{{'slug': f't{{i}}'}} for i in range(17)],\n"
            f"    }}\n"
            f"    sys.stdout.write(json.dumps(payload) + '\\n'); sys.exit(0)\n"
            "sys.exit(2)\n"
        ),
        "zedi": (
            f"#!/usr/bin/env python3\n{env_guard}"
            + (f"sys.exit({zedi_rc_override})\n" if zedi_rc_override is not None else "")
            + "if args == ['--version']: sys.stdout.write('zedi 0.9.1\\n'); sys.exit(0)\n"
            f"if args == ['--help']: sys.stdout.write({zedi_help!r}); sys.exit(0)\n"
            "if '--target' in args: sys.stderr.write(\"error: unrecognized option '--target'\\n\"); sys.exit(2)\n"
            "if args == ['-e', '21 * 2']: sys.stdout.write('42\\n'); sys.exit(0)\n"
            "sys.exit(2)\n"
        ),
        "zedsh": (
            f"#!/usr/bin/env python3\n{env_guard}"
            "if args == ['--version']: sys.stdout.write('zedsh 0.9.1\\n'); sys.exit(0)\n"
            f"if args == ['--help']: sys.stdout.write({zedsh_help!r}); sys.exit(0)\n"
            "if '--target' in args: sys.stderr.write(\"error: unrecognized option '--target'\\n\"); sys.exit(2)\n"
            "if args == ['-c', '21 * 2']: sys.stdout.write('42\\n'); sys.exit(0)\n"
            "sys.exit(2)\n"
        ),
    }

    for name, src in scripts.items():
        p = bin_dir / name
        p.write_text(src, encoding="utf-8")
        p.chmod(0o755)


def make_clean_fake_repo(root: Path) -> Path:
    """Create a minimal repo layout with ZERO legacy C shims and all required source paths."""
    req_files = [
        pipe.STAGE1_DRIVER_MAIN_REL,
        pipe.BUILD_BACKEND_DYNLIBS_REL,
        "zed/backend/zabi_v1/zabi_v1_manifest_table.zed",
        "zed/backend/zabi_v1/zabi_v1_plugin_abi.zed",
        "zed/backend/zabi_v1/zabi_v1_elf64_emit.zed",
        *(spec["main_zed"] for spec in pipe.STANDALONE_4BIN_SPECS),
        *(
            f"zed/backend/plugins/be_{stem.removeprefix('libzed_be_')}_plugin.zed"
            for stem in pipe.CANONICAL_BE_STEMS
        ),
        *(
            f"zed/backend/os_plugins/os_{stem.removeprefix('libzed_os_')}_plugin.zed"
            for stem in pipe.CANONICAL_OS_STEMS
        ),
    ]
    for rel in req_files:
        fp = root / rel
        fp.parent.mkdir(parents=True, exist_ok=True)
        fp.write_text("// stub\n", encoding="utf-8")
    return root


class TestBootV27ZeroCShimPipeline(unittest.TestCase):
    """Comprehensive unit & negative-control test suite for BOOT v27 pipeline (`agy62h`)."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="test_62h_boot_v27_")
        self.work_dir = Path(self._tmp.name)
        self.fake_stage0 = self.work_dir / "fake_stage0"
        self.fake_stage0.write_text("#!/usr/bin/env sh\necho 'zed-stage1 0.9.1'\n", encoding="utf-8")
        self.fake_stage0.chmod(0o755)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run_cli(self, args: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(PIPELINE_SCRIPT), *args],
            cwd=str(REPO_ROOT),
            text=True,
            capture_output=True,
            check=False,
        )

    # ------------------------------------------------------------------
    # 1. CLI Flags, Validation & Dry-Run Plan
    # ------------------------------------------------------------------
    def test_01_cli_help_and_required_flags(self) -> None:
        proc = self._run_cli(["--help"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        for flag in ("--stage0", "--out-dir", "--jobs", "--dry-run", "--allow-shim-present", "--ld"):
            self.assertIn(flag, proc.stdout)

        # Missing required args fail with argparse exit code 2
        self.assertEqual(self._run_cli(["--dry-run"]).returncode, 2)
        self.assertEqual(self._run_cli(["--stage0", str(self.fake_stage0)]).returncode, 2)
        self.assertEqual(
            self._run_cli(
                [
                    "--stage0",
                    str(self.fake_stage0),
                    "--out-dir",
                    str(self.work_dir / "out"),
                    "--jobs",
                    "0",
                    "--dry-run",
                ]
            ).returncode,
            2,
        )

    def test_02_dry_run_rejects_bad_stage0_out_dir_and_linker(self) -> None:
        clean_repo = make_clean_fake_repo(self.work_dir / "clean_repo")

        # Non-existent --stage0
        p1 = self._run_cli(
            [
                "--repo-root",
                str(clean_repo),
                "--stage0",
                str(self.work_dir / "does_not_exist"),
                "--out-dir",
                str(self.work_dir / "out"),
                "--dry-run",
            ]
        )
        self.assertNotEqual(p1.returncode, 0)
        self.assertIn("not found", p1.stderr.lower())

        # Non-executable --stage0
        non_exec = self.work_dir / "non_exec_stage0"
        non_exec.write_text("#!/bin/sh\n", encoding="utf-8")
        non_exec.chmod(0o644)
        p2 = self._run_cli(
            [
                "--repo-root",
                str(clean_repo),
                "--stage0",
                str(non_exec),
                "--out-dir",
                str(self.work_dir / "out"),
                "--dry-run",
            ]
        )
        self.assertNotEqual(p2.returncode, 0)

        # Forbidden --out-dir ending in /bin or containing bin/lib
        for bad_out in (
            self.work_dir / "prefix/bin",
            self.work_dir / "prefix/bin/lib",
            self.work_dir / "prefix/bin/lib64/zed",
        ):
            pb = self._run_cli(
                [
                    "--repo-root",
                    str(clean_repo),
                    "--stage0",
                    str(self.fake_stage0),
                    "--out-dir",
                    str(bad_out),
                    "--dry-run",
                ]
            )
            self.assertNotEqual(pb.returncode, 0, f"expected fail-closed for out-dir={bad_out}")
            self.assertIn("bin", pb.stderr.lower())

        # Forbidden --ld C compilers / C shims
        for bad_ld in ("gcc", "cc", "clang", "/usr/bin/cc", "rt_shim.o"):
            pl = self._run_cli(
                [
                    "--repo-root",
                    str(clean_repo),
                    "--stage0",
                    str(self.fake_stage0),
                    "--out-dir",
                    str(self.work_dir / "out"),
                    "--ld",
                    bad_ld,
                    "--dry-run",
                ]
            )
            self.assertNotEqual(pl.returncode, 0, f"expected fail-closed for --ld {bad_ld}")

        # Forbidden linker tokens rejected by build_static_link_cmd
        for bad_tok in (
            Path("rt_shim.o"),
            Path("mcp_tty_bridge.c"),
            Path("main_shim.o"),
            Path("libc.a"),
            Path("crt1.o"),
        ):
            with self.assertRaises(pipe.PipelineAuditError):
                pipe.build_static_link_cmd(
                    "ld.lld",
                    bad_tok,
                    Path("s2.o"),
                    Path("libzed_rt_pure_full.a"),
                    Path("s2"),
                )

    def test_03_stage1_legacy_shim_guard_and_dry_run_plan(self) -> None:
        clean_repo = make_clean_fake_repo(self.work_dir / "repo_clean")
        out_dir = self.work_dir / "release_out"

        # Clean repo passes WITHOUT --allow-shim-present
        proc_clean = self._run_cli(
            [
                "--repo-root",
                str(clean_repo),
                "--stage0",
                str(self.fake_stage0),
                "--out-dir",
                str(out_dir),
                "--jobs",
                "4",
                "--dry-run",
            ]
        )
        self.assertEqual(proc_clean.returncode, 0, proc_clean.stderr)
        plan = json.loads(proc_clean.stdout)
        self.assertEqual(plan["schema"], pipe.DRY_RUN_SCHEMA)
        self.assertTrue(plan["dry_run"])
        self.assertTrue(plan["ok"])
        self.assertEqual(plan["jobs"], 4)
        self.assertEqual(plan["linker"], "ld.lld")
        self.assertEqual(plan["c_compiler_invocations"], 0)
        self.assertEqual(plan["strict_zero_leak_env"], pipe.STRICT_ZERO_LEAK_ENV)
        self.assertTrue(plan["stages"]["stage1_legacy_shim_and_rt"]["shim_check"]["zero_c_shim_repo_clean"])
        self.assertEqual(
            plan["stages"]["stage1_legacy_shim_and_rt"]["shim_check"]["legacy_c_shims_present"], []
        )

        # Verify all 6 stages, 4 bins entrypoints, and 12 ZABI plugins under lib/zed/backends/
        s2_link = plan["stages"]["stage2_s2"]["link_cmd"]
        self.assertEqual(s2_link[:3], ["ld.lld", "-static", "-nostdlib"])
        bins_plan = plan["stages"]["stage5_standalone_4bins"]["binaries"]
        self.assertEqual([b["name"] for b in bins_plan], ["zedc", "zedc-cross", "zedi", "zedsh"])
        self.assertEqual(
            [b["entrypoint"] for b in bins_plan],
            [
                "zed/selfhost/bins/zedc_host/main.zed",
                "zed/selfhost/bins/zedc_cross/main.zed",
                "zed/selfhost/bins/zedi/main.zed",
                "zed/selfhost/bins/zedsh/main.zed",
            ],
        )
        s6 = plan["stages"]["stage6_zabi_v1_plugins"]
        self.assertTrue(s6["backends_dir"].endswith("/lib/zed/backends"))
        self.assertFalse(pipe.has_forbidden_bin_lib_path(s6["backends_dir"]))
        self.assertEqual(len(s6["expected_plugins"]), 12)
        self.assertIn("--zero-c-shim", s6["command"])
        self.assertTrue(s6["receipt_path"].endswith("/boot_v27_receipt.json"))

        # Plant a legacy C shim in clean_repo -> MUST fail closed without --allow-shim-present
        planted = clean_repo / "zed/selfhost/stage1_driver/rt_shim.c"
        planted.parent.mkdir(parents=True, exist_ok=True)
        planted.write_text("/* legacy */\n", encoding="utf-8")
        proc_fail = self._run_cli(
            [
                "--repo-root",
                str(clean_repo),
                "--stage0",
                str(self.fake_stage0),
                "--out-dir",
                str(out_dir),
                "--dry-run",
            ]
        )
        self.assertNotEqual(proc_fail.returncode, 0)
        self.assertIn("rt_shim.c", proc_fail.stderr)

        # With --allow-shim-present -> succeeds and records presence truthfully
        proc_allow = self._run_cli(
            [
                "--repo-root",
                str(clean_repo),
                "--stage0",
                str(self.fake_stage0),
                "--out-dir",
                str(out_dir),
                "--allow-shim-present",
                "--dry-run",
            ]
        )
        self.assertEqual(proc_allow.returncode, 0, proc_allow.stderr)
        plan_allow = json.loads(proc_allow.stdout)
        sc = plan_allow["stages"]["stage1_legacy_shim_and_rt"]["shim_check"]
        self.assertFalse(sc["zero_c_shim_repo_clean"])
        self.assertTrue(sc["allow_shim_present"])
        self.assertEqual(sc["legacy_c_shims_present"], ["zed/selfhost/stage1_driver/rt_shim.c"])

        # Live workspace dry-run smoke check (mirrors pre-deletion vs post-deletion state)
        live_shims = [r for r in pipe.LEGACY_C_SHIM_FILES if (REPO_ROOT / r).exists()]
        if live_shims:
            live_fail = self._run_cli(
                ["--stage0", str(self.fake_stage0), "--out-dir", str(out_dir), "--dry-run"]
            )
            self.assertNotEqual(live_fail.returncode, 0)
            live_ok = self._run_cli(
                [
                    "--stage0",
                    str(self.fake_stage0),
                    "--out-dir",
                    str(out_dir),
                    "--allow-shim-present",
                    "--dry-run",
                ]
            )
            self.assertEqual(live_ok.returncode, 0, live_ok.stderr)
        else:
            live_ok = self._run_cli(
                ["--stage0", str(self.fake_stage0), "--out-dir", str(out_dir), "--dry-run"]
            )
            self.assertEqual(live_ok.returncode, 0, live_ok.stderr)

    # ------------------------------------------------------------------
    # 2. Real Static ELF64 Audit + Negative Controls
    # ------------------------------------------------------------------
    def test_04_static_elf_audit_and_negative_controls(self) -> None:
        ret_zero = bytes([0x31, 0xC0, 0xC3])
        # Pure-Zed `$`-mangled compiler audit helpers (e.g. `rt__archive__elf$is_forbidden_libc_sym`)
        # MUST be accepted while unmangled C-ABI symbols (`malloc`, `rt_shim_init`) fail closed.
        good_exe = build_synthetic_static_zero_shim_exe(
            self.work_dir,
            "good_static_bin",
            extra_func_syms=[
                ("rt__archive__elf$is_forbidden_libc_sym", ret_zero),
                ("host__link__aux$resolve_rt_shim_live", ret_zero),
            ],
        )
        res = pipe.audit_static_zero_shim_elf("test/good", good_exe, forbid_legacy_host_token=True)
        self.assertEqual(res["needed_count"], 0)
        self.assertEqual(res["pt_interp_count"], 0)
        self.assertEqual(res["undef_count"], 0)
        self.assertEqual(res["forbidden_sym_count"], 0)
        self.assertEqual(res["legacy_host_token_hits"], 0)
        self.assertGreater(res["bytes"], 0)
        self.assertEqual(len(res["sha256"]), 64)

        # Negative control A: symlink binary rejected
        sym_exe = self.work_dir / "sym_bin"
        sym_exe.symlink_to(good_exe)
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_static_zero_shim_elf("test/symlink", sym_exe)
        self.assertIn("non-symlink", str(ctx.exception).lower())

        # Negative control B: dynamic ELF executable with NEEDED + PT_INTERP rejected
        dyn_exe = Path(shutil.which("env") or "/bin/ls")
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_static_zero_shim_elf("test/dynamic", dyn_exe)
        self.assertRegex(str(ctx.exception).lower(), r"dynamic|needed|interp|static")

        # Negative control C: missing s1_verify_live_zero fails closed
        no_verify = build_synthetic_static_zero_shim_exe(
            self.work_dir, "no_verify_bin", include_verify_live_zero=False
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_static_zero_shim_elf("test/no_verify", no_verify)
        self.assertIn("s1_verify_live_zero", str(ctx.exception))

        # Negative control D: forbidden libc/C-shim symbol (`malloc` / `rt_shim_init`) fails closed
        for bad_sym in ("malloc", "rt_shim_init", "__libc_start_main"):
            bad_exe = build_synthetic_static_zero_shim_exe(
                self.work_dir,
                f"bad_{bad_sym}",
                extra_func_syms=[(bad_sym, bytes([0x31, 0xC0, 0xC3]))],
            )
            with self.assertRaises(pipe.PipelineAuditError) as ctx:
                pipe.audit_static_zero_shim_elf(f"test/{bad_sym}", bad_exe)
            self.assertIn(bad_sym, str(ctx.exception))

        # Negative control E: leaked legacy host-only compiler error bytes in binary fails closed
        poisoned_exe = build_synthetic_static_zero_shim_exe(
            self.work_dir,
            "poisoned_legacy_tok",
            extra_rodata_syms=[
                ("g_leaked_msg", (pipe.LEGACY_HOST_ONLY_TOKEN + "\x00").encode("utf-8"))
            ],
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_static_zero_shim_elf(
                "test/poisoned", poisoned_exe, forbid_legacy_host_token=True
            )
        self.assertIn(pipe.LEGACY_HOST_ONLY_TOKEN, str(ctx.exception))

    # ------------------------------------------------------------------
    # 3. SHA-256 Fixpoint Equality Assertion (s3.o == s4.o) + Negative Controls
    # ------------------------------------------------------------------
    def test_05_fixpoint_sha256_equality_and_negative_controls(self) -> None:
        s2_o = self.work_dir / "s2.o"
        s3_o = self.work_dir / "s3.o"
        s4_o = self.work_dir / "s4.o"
        s3_exe = self.work_dir / "s3"
        s4_exe = self.work_dir / "s4"

        s2_o.write_bytes(b"\x7fELF_STAGE2_BASELINE_BYTES")
        payload_o = b"\x7fELF_STAGE3_AND_4_IDENTICAL_OBJECT_" * 128
        payload_exe = b"\x7fELF_STAGE3_AND_4_IDENTICAL_EXE_" * 64
        s3_o.write_bytes(payload_o)
        s4_o.write_bytes(payload_o)
        s3_exe.write_bytes(payload_exe)
        s4_exe.write_bytes(payload_exe)

        fx = pipe.verify_fixpoint_equal(s3_o, s4_o, s3_exe=s3_exe, s4_exe=s4_exe, s2_obj=s2_o)
        self.assertTrue(fx["s3_o_eq_s4_o"])
        self.assertTrue(fx["s3_eq_s4"])
        self.assertFalse(fx["s2_o_eq_s3_o"])
        self.assertEqual(fx["s3_o_sha256"], fx["s4_o_sha256"])
        self.assertEqual(fx["s3_sha256"], fx["s4_sha256"])

        # Negative control 1: single-byte divergence in s4.o MUST FAIL CLOSED!
        mutated = bytearray(payload_o)
        mutated[123] ^= 0x01
        s4_o.write_bytes(bytes(mutated))
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_fixpoint_equal(s3_o, s4_o)
        self.assertIn("s3.o != s4.o", str(ctx.exception))
        self.assertIn("first_diff_offset=123", str(ctx.exception))

        # Negative control 2: length divergence in s4.o MUST FAIL CLOSED!
        s4_o.write_bytes(payload_o + b"\x00")
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_fixpoint_equal(s3_o, s4_o)
        self.assertIn("s3.o != s4.o", str(ctx.exception))

        # Negative control 3: s3.o == s4.o but linked s3 != s4 MUST FAIL CLOSED!
        s4_o.write_bytes(payload_o)
        s4_exe.write_bytes(payload_exe[:-1] + b"X")
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_fixpoint_equal(s3_o, s4_o, s3_exe=s3_exe, s4_exe=s4_exe)
        self.assertIn("s3 != s4", str(ctx.exception))

        # Negative control 4: empty s4.o MUST FAIL CLOSED!
        s4_o.write_bytes(b"")
        with self.assertRaises(pipe.PipelineAuditError):
            pipe.verify_fixpoint_equal(s3_o, s4_o)

    # ------------------------------------------------------------------
    # 4. readelf -r Perceus RC/Box Relocation Telemetry & Delta
    # ------------------------------------------------------------------
    def test_06_readelf_rc_reloc_parser_and_delta(self) -> None:
        stage0_archive_relocs = """
File: /tmp/boot/libzed_rt_pure_full.a(z13_slab_rc.o)

Relocation section '.rela.text' at offset 0xa0 contains 6 entries:
    Offset             Info             Type               Symbol's Value  Symbol's Name + Addend
000000000000000b  0000000400000004 R_X86_64_PLT32         0000000000000000 s1_rc_dup - 4
000000000000001b  0000000500000004 R_X86_64_PLT32         0000000000000000 s1_rc_drop - 4
000000000000002b  0000000600000004 R_X86_64_PLT32         0000000000000000 s1_int_drop - 4
000000000000003b  0000000700000004 R_X86_64_PLT32         0000000000000000 s1_int_drop - 4
000000000000004b  0000000800000004 R_X86_64_PLT32         0000000000000000 s1_box_alloc - 4
000000000000005b  0000000900000004 R_X86_64_PLT32         0000000000000000 s1_arr_empty - 4

File: /tmp/boot/libzed_rt_pure_full.a(z20d_gap_s1_gap_arr.o)

Relocation section '.rela.text' at offset 0xb0 contains 4 entries:
    Offset             Info             Type               Symbol's Value  Symbol's Name + Addend
0000000000000010  0000000100000004 R_X86_64_PLT32         0000000000000000 s1_rc_drop - 4
0000000000000020  0000000200000004 R_X86_64_PLT32         0000000000000000 s1_int_drop - 4
0000000000000030  0000000300000004 R_X86_64_PLT32         0000000000000000 s1_box_alloc - 4
0000000000000040  0000000400000004 R_X86_64_PLT32         0000000000000000 s1_rc_drop_tagged - 4
"""
        s2_archive_relocs = """
File: /tmp/boot/libzed_rt_pure_full_v27.a(z13_slab_rc.o)

Relocation section '.rela.text' at offset 0xa0 contains 3 entries:
    Offset             Info             Type               Symbol's Value  Symbol's Name + Addend
000000000000001b  0000000500000004 R_X86_64_PLT32         0000000000000000 s1_rc_drop - 4
000000000000002b  0000000600000004 R_X86_64_PLT32         0000000000000000 s1_int_drop - 4
000000000000005b  0000000900000004 R_X86_64_PLT32         0000000000000000 s1_arr_empty - 4

File: /tmp/boot/libzed_rt_pure_full_v27.a(z20d_gap_s1_gap_arr.o)

Relocation section '.rela.text' at offset 0xb0 contains 1 entries:
    Offset             Info             Type               Symbol's Value  Symbol's Name + Addend
0000000000000010  0000000100000004 R_X86_64_PLT32         0000000000000000 s1_rc_drop - 4
"""
        base = pipe.parse_readelf_relocs(stage0_archive_relocs)
        cand = pipe.parse_readelf_relocs(s2_archive_relocs)

        self.assertEqual(base["core_rc_total"], 8)  # 1 dup + 2 drop + 3 int_drop + 2 box_alloc
        self.assertEqual(base["all_rc_box_total"], 9)  # +1 s1_rc_drop_tagged
        self.assertEqual(base["total_relocations"], 10)
        self.assertEqual(base["member_count"], 2)

        self.assertEqual(cand["core_rc_total"], 3)  # 0 dup + 2 drop + 1 int_drop + 0 box_alloc
        self.assertEqual(cand["all_rc_box_total"], 3)
        self.assertEqual(cand["total_relocations"], 4)

        delta = pipe.compute_rc_reloc_delta(
            base, cand, baseline_label="stage0", candidate_label="s2"
        )
        self.assertEqual(delta["core_rc_delta"], -5)
        self.assertEqual(delta["core_rc_pct_delta"], -62.5)
        self.assertEqual(delta["all_rc_box_delta"], -6)
        self.assertEqual(delta["delta_by_symbol"]["s1_rc_dup"], -1)
        self.assertEqual(delta["delta_by_symbol"]["s1_int_drop"], -2)
        self.assertEqual(delta["delta_by_symbol"]["s1_box_alloc"], -2)
        self.assertEqual(delta["delta_by_symbol"]["s1_rc_drop_tagged"], -1)
        self.assertEqual(delta["changed_member_count"], 2)

    # ------------------------------------------------------------------
    # 5. 4-Binary Tree-Shaking Size Delta & nm Symbol Separation
    # ------------------------------------------------------------------
    def test_07_4bin_size_delta_and_nm_separation_negative_controls(self) -> None:
        good_sz = pipe.verify_4bin_tree_shake_size_delta(
            {"zedc": 12_000_000, "zedc-cross": 18_500_000, "zedi": 3_200_000, "zedsh": 3_100_000},
            obj_sizes={"zedc": 9_000_000, "zedc-cross": 15_000_000, "zedi": 2_100_000, "zedsh": 2_000_000},
            text_sizes={"zedc": 6_000_000, "zedc-cross": 10_000_000, "zedi": 1_200_000, "zedsh": 1_100_000},
        )
        self.assertTrue(good_sz["zedc_smaller_than_zedc_cross"])
        self.assertEqual(good_sz["zedc_vs_zedc_cross_saved_bytes"], 6_500_000)
        self.assertEqual(good_sz["zedc_o_vs_zedc_cross_o_saved_bytes"], 6_000_000)
        self.assertEqual(good_sz["zedc_text_vs_zedc_cross_text_saved_bytes"], 4_000_000)

        # Negative controls: zedc == zedc-cross, zedc > zedc-cross, zedc.o >= zedc-cross.o
        with self.assertRaises(pipe.PipelineAuditError):
            pipe.verify_4bin_tree_shake_size_delta(
                {"zedc": 18_000_000, "zedc-cross": 18_000_000, "zedi": 3_000_000, "zedsh": 3_000_000}
            )
        with self.assertRaises(pipe.PipelineAuditError):
            pipe.verify_4bin_tree_shake_size_delta(
                {"zedc": 19_000_000, "zedc-cross": 18_000_000, "zedi": 3_000_000, "zedsh": 3_000_000}
            )
        with self.assertRaises(pipe.PipelineAuditError):
            pipe.verify_4bin_tree_shake_size_delta(
                {"zedc": 12_000_000, "zedc-cross": 18_000_000, "zedi": 3_000_000, "zedsh": 3_000_000},
                obj_sizes={"zedc": 15_000_000, "zedc-cross": 15_000_000, "zedi": 2_000_000, "zedsh": 2_000_000},
            )

        # nm symbol separation: positive + allowed inert metadata + negative controls
        ret_zero = bytes([0x31, 0xC0, 0xC3])
        zedc_spec = next(s for s in pipe.STANDALONE_4BIN_SPECS if s["name"] == "zedc")
        zedi_spec = next(s for s in pipe.STANDALONE_4BIN_SPECS if s["name"] == "zedi")

        clean_zedc_o = build_synthetic_elf64_rel_obj(
            self.work_dir / "clean_zedc.o",
            func_syms=[
                ("zed_main", ret_zero),
                ("route_zedc_host_cli", ret_zero),
                ("zedc_full_target_types__target_emit_options_kintex7", ret_zero),
            ],
        )
        sep_ok = pipe.audit_4bin_nm_symbol_separation(zedc_spec, clean_zedc_o)
        self.assertTrue(sep_ok["ok"])
        self.assertEqual(sep_ok["forbidden_hits"], 0)

        leaked_zedc_o = build_synthetic_elf64_rel_obj(
            self.work_dir / "leaked_zedc.o",
            func_syms=[("zed_main", ret_zero), ("emit_kintex7_bitstream", ret_zero)],
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_4bin_nm_symbol_separation(zedc_spec, leaked_zedc_o)
        self.assertIn("emit_kintex7_bitstream", str(ctx.exception))

        leaked_zedi_o = build_synthetic_elf64_rel_obj(
            self.work_dir / "leaked_zedi.o",
            func_syms=[("zed_main", ret_zero), ("stage1_driver__compile", ret_zero)],
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_4bin_nm_symbol_separation(zedi_spec, leaked_zedi_o)
        self.assertIn("stage1_driver__compile", str(ctx.exception))

    # ------------------------------------------------------------------
    # 6. 4-Binary CLI Disjointness, Zero Legacy Host-Only Error & Zero Leaks
    # ------------------------------------------------------------------
    def test_08_4bin_cli_disjointness_and_negative_controls(self) -> None:
        good_dir = self.work_dir / "cli_good"
        write_mock_4bins(good_dir)
        res = pipe.verify_4bin_cli_disjointness(good_dir)
        self.assertTrue(res["ok"])
        self.assertTrue(res["zero_leaks_verified"])
        self.assertTrue(res["zero_legacy_host_only_token"])
        self.assertFalse(res["zedc"]["has_target_in_help"])
        self.assertTrue(res["zedc-cross"]["has_target_in_help"])
        self.assertEqual(res["zedc"]["target_reject_rc"], 2)

        # Negative control 1: zedc --help leaks --target -> MUST FAIL CLOSED!
        d1 = self.work_dir / "cli_zedc_target_leak"
        write_mock_4bins(d1, zedc_help_extra="  --target <triple>\n")
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_4bin_cli_disjointness(d1)
        self.assertIn("--target", str(ctx.exception))

        # Negative control 2: zedc-cross --help omits --target -> MUST FAIL CLOSED!
        d2 = self.work_dir / "cli_cross_no_target"
        write_mock_4bins(d2, cross_help_override="zedc-cross 0.9.1\nOptions:\n  --help\n")
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_4bin_cli_disjointness(d2)
        self.assertIn("--target", str(ctx.exception))

        # Negative control 3: legacy host-only error leaked in zedc stderr -> MUST FAIL CLOSED!
        d3 = self.work_dir / "cli_legacy_token_stderr"
        write_mock_4bins(
            d3,
            zedc_target_stderr=f"error[{pipe.LEGACY_HOST_ONLY_TOKEN}]: unrecognized option '--target'\n",
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_4bin_cli_disjointness(d3)
        self.assertIn(pipe.LEGACY_HOST_ONLY_TOKEN, str(ctx.exception))

        # Negative control 4: legacy host-only error leaked in zedc --version stdout -> MUST FAIL CLOSED!
        d4 = self.work_dir / "cli_legacy_token_stdout"
        write_mock_4bins(
            d4,
            zedc_version=f"zedc 0.9.1 (host-only static; {pipe.LEGACY_HOST_ONLY_TOKEN})\n",
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_4bin_cli_disjointness(d4)
        self.assertIn(pipe.LEGACY_HOST_ONLY_TOKEN, str(ctx.exception))

        # Negative control 5: zedc-cross search_dirs includes bin/lib -> MUST FAIL CLOSED!
        d5 = self.work_dir / "cli_cross_bin_lib"
        write_mock_4bins(d5, cross_search_dirs=["/opt/zed/bin/lib/zed/backends"])
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_4bin_cli_disjointness(d5)
        self.assertIn("bin/lib", str(ctx.exception).lower())

        # Negative control 6: binary triggers leak trap (rc=86) -> MUST FAIL CLOSED!
        d6 = self.work_dir / "cli_leak_rc86"
        write_mock_4bins(d6, zedi_rc_override=86)
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.verify_4bin_cli_disjointness(d6)
        self.assertIn("LEAK TRAP", str(ctx.exception))

        # Negative control 7: zedi --help leaks --target -> MUST FAIL CLOSED!
        d7 = self.work_dir / "cli_zedi_target_leak"
        write_mock_4bins(d7, zedi_help_extra="  --target <triple>\n")
        with self.assertRaises(pipe.PipelineAuditError):
            pipe.verify_4bin_cli_disjointness(d7)

        # Negative control 8: zedsh --help leaks --eval -> MUST FAIL CLOSED!
        d8 = self.work_dir / "cli_zedsh_eval_leak"
        write_mock_4bins(d8, zedsh_help_extra="  --eval <CODE>\n")
        with self.assertRaises(pipe.PipelineAuditError):
            pipe.verify_4bin_cli_disjointness(d8)

    # ------------------------------------------------------------------
    # 7. Stage 6: 12 ZABI v1 Plugins + Non-bin/lib Layout + Negative Controls
    # ------------------------------------------------------------------
    def test_09_12_zabi_plugins_audit_and_negative_controls(self) -> None:
        out_dir = self.work_dir / "stage6_out"
        backends_dir = out_dir / "lib" / "zed" / "backends"
        (out_dir / "bin").mkdir(parents=True, exist_ok=True)
        synth_work = self.work_dir / "zabi_synth"
        synth_work.mkdir(parents=True, exist_ok=True)

        for stem in pipe.CANONICAL_12_STEMS:
            build_synthetic_zabi_plugin_so(backends_dir / f"{stem}.so", stem, synth_work)

        audit = pipe.audit_12_zabi_plugins_dir(out_dir)
        self.assertEqual(audit["plugin_count"], 12)
        self.assertEqual(audit["be_count"], 8)
        self.assertEqual(audit["os_count"], 4)
        self.assertTrue(audit["zero_bin_lib_layout"])
        self.assertEqual(audit["c_compiler_invocations"], 0)
        for p in audit["plugins"]:
            self.assertEqual(p["needed_count"], 0)
            self.assertEqual(p["pt_interp_count"], 0)
            self.assertEqual(p["undef_count"], 0)
            self.assertTrue(p["manifest_magic_ok"])
            self.assertEqual(p["zabi_exports"], sorted(pipe.ZABI_V1_REQUIRED_EXPORTS))

        # Negative control 1: forbidden bin/lib directory present -> MUST FAIL CLOSED!
        bad_bin_lib = out_dir / "bin" / "lib"
        bad_bin_lib.mkdir(parents=True, exist_ok=True)
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_12_zabi_plugins_dir(out_dir)
        self.assertIn("bin/lib", str(ctx.exception).lower())
        shutil.rmtree(bad_bin_lib)

        # Negative control 2: missing plugin -> MUST FAIL CLOSED!
        mcu_so = backends_dir / "libzed_be_mcu.so"
        mcu_backup = mcu_so.read_bytes()
        mcu_so.unlink()
        with self.assertRaises(pipe.PipelineAuditError):
            pipe.audit_12_zabi_plugins_dir(out_dir)
        mcu_so.write_bytes(mcu_backup)

        # Negative control 3: plugin missing required export -> MUST FAIL CLOSED!
        bad_exp_so = synth_work / "bad_exp.so"
        build_synthetic_zabi_plugin_so(
            bad_exp_so,
            "libzed_be_x64",
            synth_work,
            exports=("__zed_zabi_v1_manifest", "__zed_zabi_v1_init"),
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_zabi_v1_plugin_so(bad_exp_so, "libzed_be_x64")
        self.assertIn("__zed_zabi_v1_dispatch", str(ctx.exception))

        # Negative control 4: plugin leaks extra unexpected dynamic symbol -> MUST FAIL CLOSED!
        extra_exp_so = synth_work / "extra_exp.so"
        build_synthetic_zabi_plugin_so(
            extra_exp_so,
            "libzed_be_x64",
            synth_work,
            exports=(*pipe.ZABI_V1_REQUIRED_EXPORTS, "leaked_internal_helper"),
            extra_funcs=["leaked_internal_helper"],
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_zabi_v1_plugin_so(extra_exp_so, "libzed_be_x64")
        self.assertIn("leaked_internal_helper", str(ctx.exception))

        # Negative control 5: plugin missing ZABI v1 magic bytes -> MUST FAIL CLOSED!
        bad_magic_so = synth_work / "bad_magic.so"
        build_synthetic_zabi_plugin_so(
            bad_magic_so, "libzed_be_x64", synth_work, include_magic=False
        )
        with self.assertRaises(pipe.PipelineAuditError) as ctx:
            pipe.audit_zabi_v1_plugin_so(bad_magic_so, "libzed_be_x64")
        self.assertIn("magic", str(ctx.exception).lower())

    # ------------------------------------------------------------------
    # 8. Atomic Receipt JSON Serialization Helper
    # ------------------------------------------------------------------
    def test_10_atomic_receipt_write_and_permissions(self) -> None:
        receipt_path = self.work_dir / "nested" / "boot_v27_receipt.json"
        sample: dict[str, Any] = {
            "schema": pipe.RECEIPT_SCHEMA,
            "status": "PASS",
            "stage3_4_fixpoint": {"fixpoint": {"s3_o_eq_s4_o": True}},
        }
        pipe._write_json_atomic(receipt_path, sample)
        self.assertTrue(receipt_path.is_file())
        loaded = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(loaded, sample)
        mode = stat.S_IMODE(receipt_path.stat().st_mode)
        self.assertEqual(mode, 0o644)


if __name__ == "__main__":
    unittest.main(verbosity=2)
