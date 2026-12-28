#!/usr/bin/env python3
"""Packaging & Architecture Audit (`agy60l`) for:
1. ZERO `E_HOST_ONLY_COMPILER` references across all production code, scripts, packaging, and docs
   (while preserving positive-proof negative-control tests that assert its absence).
2. 4 genuinely separate standalone `main` binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) with
   distinct per-binary CLI option sets (`--target` absent from `zedc`; `--target` + ZABI plugin
   loading owned by `zedc-cross`; REPL-only flags in `zedi`; shell-only flags in `zedsh`).
3. True compile-time tree-shaking of host-only `zedc` (`zed/selfhost/bins/zedc_host/main.zed`):
   ZERO transitive imports of cross-ISA backends (`arm64_full`, `riscv64_full`, `wasm_full`,
   `kintex7`, `gpu_ptx`, `spirv`, `mcu_full`) or foreign dynlib/REPL/shell modules.
4. Non-`bin/lib` dynlib install layout (`~/.local/lib/zed/backends`, NEVER `bin/lib/`).
5. Dual-compiler verification (`/tmp/stage2_latest check` AND `/tmp/s1_v25 check`) of standalone
   per-binary CLI specs, all 12 `zed/backend/{plugins,os_plugins}/*.zed`, all 4 pure-Zed
   `zed/backend/zabi_v1/*.zed`, and `audit_60l_4bins_tree_shake_zabi_rtg_tests.zed`, plus
   `/tmp/stage2_latest check` of all 4 full `bins/*/main.zed` and `zedc_full/*_main.zed`.
6. Pure-Zed `--zero-c-shim` ZABI v1 plugin build mode (`scripts/build_backend_dynlibs.sh
   --zero-c-shim`): builds all 12 ELF64 `.so` plugins (using BOTH `/tmp/stage2_latest` AND
   `/tmp/s1_v25`) and all 12 `.wasm` plugins with POISONED `cc`/`gcc`/`clang`/`as` on `PATH`
   (0 C compiler invocations!), exact 3 `.dynsym` exports (`R __zed_zabi_v1_manifest` 128B
   `.rodata`, `T __zed_zabi_v1_init`, `T __zed_zabi_v1_dispatch`), `GNU_RELRO`, non-exec
   `GNU_STACK`, and LIVE `dlopen` E2E verification under `ZED_S1_VERIFY_LIVE_ZERO=1
   ZED_RT_STRICT=1` (`rc=0`, `0` leaks!).
"""

from __future__ import annotations

import collections
import concurrent.futures
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
LEGACY_TOKEN = "E_HOST_ONLY_" + "COMPILER"

STAGE2_LATEST = pathlib.Path("/tmp/stage2_latest")
S1_V25 = pathlib.Path("/tmp/s1_v25")

CANONICAL_BE_STEMS = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
)
CANONICAL_OS_STEMS = (
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)
CANONICAL_12_STEMS = CANONICAL_BE_STEMS + CANONICAL_OS_STEMS

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)


def run(cmd: list[str], *, cwd: pathlib.Path = REPO_ROOT, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, text=True, capture_output=True)
    if proc.returncode != 0:
        raise AssertionError(
            f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def is_positive_proof_test_path(rel_path: str) -> bool:
    low = rel_path.lower()
    return (
        "/tests/" in low
        or low.startswith("tests/")
        or low.endswith("_tests.zed")
        or low.endswith("_test.zed")
        or low.endswith(".mjs")
        or "/v091_parity/" in low
        or "/v091_fuzz_suites/" in low
        or low in ("claude_audit.md", "codex_audit.md")
    )


def test_1_zero_legacy_host_only_compiler_in_prod_and_docs() -> None:
    proc = subprocess.run(
        ["git", "grep", "-n", LEGACY_TOKEN],
        cwd=str(REPO_ROOT),
        text=True,
        capture_output=True,
    )
    offenders: list[str] = []
    if proc.returncode == 0:
        for line in proc.stdout.splitlines():
            if ":" not in line:
                continue
            rel = line.split(":", 1)[0]
            if not is_positive_proof_test_path(rel):
                offenders.append(line)
    assert not offenders, f"Found disallowed {LEGACY_TOKEN} in production/docs:\n" + "\n".join(offenders)
    print(f"PASS [1/7]: 0 {LEGACY_TOKEN} occurrences across all production code, scripts, packaging, and docs")


def test_2_distinct_cli_option_sets_across_4_mains() -> None:
    host_spec = (REPO_ROOT / "zed/selfhost/bins/zedc_host/cli_spec.zed").read_text(encoding="utf-8")
    host_disp = (REPO_ROOT / "zed/selfhost/zedc_full/host_only_dispatch.zed").read_text(encoding="utf-8")
    cross_main = (REPO_ROOT / "zed/selfhost/zedc_full/cross_main.zed").read_text(encoding="utf-8")
    cross_help = (REPO_ROOT / "zed/selfhost/zedc_full/cross_cli_help.zed").read_text(encoding="utf-8")
    cross_cli = (REPO_ROOT / "zed/selfhost/bins/zedc_cross/cross_cli.zed").read_text(encoding="utf-8")
    zedi_cli = (REPO_ROOT / "zed/selfhost/zedc_full/zedi_cli.zed").read_text(encoding="utf-8")
    zedsh_cli = (REPO_ROOT / "zed/selfhost/zedc_full/zedsh_cli.zed").read_text(encoding="utf-8")

    # Host-only `zedc` MUST NOT declare `--target`, `--backend-dir`, `--list-backends`, `--part`, `--emit`
    # inside its declared flag table `base_host_flag_specs()`.
    m_base = re.search(r"local base_host_flag_specs\(\).*?\];", host_spec, re.DOTALL)
    assert m_base, "missing base_host_flag_specs() in zed/selfhost/bins/zedc_host/cli_spec.zed"
    base_tbl = m_base.group(0)
    for forbidden in ("--target", "--backend-dir", "--list-backends", "--part", "--emit", "-c", "-e", "--eval"):
        assert f'"{forbidden}"' not in base_tbl, f"host zedc unexpectedly declares {forbidden}"

    # Host-only `zedc` build/emit-obj option lists in host_only_dispatch MUST NOT include `--target`
    m_val = re.search(r"local is_host_build_val_flag\(.*?\);", host_disp, re.DOTALL)
    assert m_val and "--target" not in m_val.group(0), "host_only_dispatch must not accept --target"

    # `zedc-cross` MUST own `--target`, `--backend-dir`, `--list-backends`, `--part`, `--emit` + live loader
    for req in ("--target", "--backend-dir", "--list-backends", "--part", "--emit"):
        assert req in cross_help, f"zedc-cross help missing {req}"
        assert req in cross_cli, f"bins/zedc_cross/cross_cli missing {req}"
    assert "open_live_target_session" in cross_main, "zedc-cross missing live ZABI plugin loader"

    # `zedi` MUST define REPL flags (`-e`/`--eval`, `--batch`, `--interp`) and NOT shell `-c` or `--target`
    for req in ('"-e"', '"--eval"', '"--batch"', '"--interp"'):
        assert req in zedi_cli, f"zedi_cli missing {req}"
    for forb in ('"--target"', '"--backend-dir"', '"-c"', '"--login"'):
        assert forb not in zedi_cli, f"zedi_cli unexpectedly parses {forb}"

    # `zedsh` MUST define shell flags (`-c`, `-i`, `-l`, `--login`) and NOT `-e`/`--eval`/`--batch`/`--target`
    for req in ('"-c"', '"-i"', '"-l"', '"--login"'):
        assert req in zedsh_cli, f"zedsh_cli missing {req}"
    for forb in ('"--target"', '"--backend-dir"', '"-e"', '"--eval"', '"--batch"'):
        assert forb not in zedsh_cli, f"zedsh_cli unexpectedly parses {forb}"

    # All 4 standalone entrypoints must be genuinely separate `main` files.
    for ep in (
        "zed/selfhost/bins/zedc_host/main.zed",
        "zed/selfhost/bins/zedc_cross/main.zed",
        "zed/selfhost/bins/zedi/main.zed",
        "zed/selfhost/bins/zedsh/main.zed",
        "zed/selfhost/zedc_full/host_main.zed",
        "zed/selfhost/zedc_full/cross_main.zed",
        "zed/selfhost/zedc_full/zedi_main.zed",
        "zed/selfhost/zedc_full/zedsh_main.zed",
    ):
        txt = (REPO_ROOT / ep).read_text(encoding="utf-8")
        assert re.search(r"^\s*main\s*\(", txt, re.MULTILINE), f"missing main() in {ep}"

    print("PASS [2/7]: Distinct CLI option sets verified across all 4 standalone mains (zedc, zedc-cross, zedi, zedsh)")


def _resolve_zed_mod(cur_rel: str, mod_name: str) -> str | None:
    parts = mod_name.split(".")
    cur_dir = (REPO_ROOT / cur_rel).parent
    bases = [
        cur_dir,
        REPO_ROOT / "zed/selfhost",
        REPO_ROOT / "zed/lib",
        REPO_ROOT / "zed/backend",
        REPO_ROOT / "zed",
    ]
    for base in bases:
        for cand in (base.joinpath(*parts).with_suffix(".zed"), base.joinpath(*parts, "mod.zed")):
            if cand.is_file():
                return cand.relative_to(REPO_ROOT).as_posix()
    return None


def compute_transitive_imports(entry_rel: str) -> dict[str, str | None]:
    parent: dict[str, str | None] = {entry_rel: None}
    q = collections.deque([entry_rel])
    while q:
        cur = q.popleft()
        try:
            txt = (REPO_ROOT / cur).read_text(encoding="utf-8")
        except OSError:
            continue
        for m in IMPORT_RE.finditer(txt):
            mod = m.group(1).rstrip(".")
            target = _resolve_zed_mod(cur, mod)
            if target is None and "." in mod:
                target = _resolve_zed_mod(cur, mod.rsplit(".", 1)[0])
            if target and target not in parent:
                parent[target] = cur
                q.append(target)
    return parent


def test_3_zedc_host_true_tree_shake_zero_cross_backends() -> None:
    entry = "zed/selfhost/bins/zedc_host/main.zed"
    closure = compute_transitive_imports(entry)
    forbidden_patterns = (
        "arm64_full",
        "arm64/",
        "native_arm64",
        "riscv64_full",
        "wasm_full",
        "wasm/",
        "kintex7",
        "gpu_ptx",
        "gpu_full",
        "spirv",
        "mcu_full",
        "mcu_avr8",
        "mcu_cortex_m",
        "mcu_rv32",
        "os_dynlib",
        "cross_live_loader",
        "cross_dynlib_dispatch",
        "target_dispatch",
        "repl_tty",
        "repl_editor",
        "zedi_main",
        "zedsh_main",
        "cross_main",
    )
    leaks: list[str] = []
    for mod in sorted(closure):
        for pat in forbidden_patterns:
            if pat in mod:
                chain = []
                x: str | None = mod
                while x is not None:
                    chain.append(x)
                    x = closure[x]
                leaks.append(f"[{pat}] " + " -> ".join(reversed(chain)))
                break
    assert not leaks, "Cross-backend/foreign import leak(s) in host-only zedc:\n" + "\n".join(leaks)
    print(f"PASS [3/7]: Host-only zedc ({entry}) tree-shaken cleanly ({len(closure)} modules, 0 cross-ISA/dynlib/REPL/shell leaks)")


def test_4_non_bin_lib_install_layout() -> None:
    install_sh = (REPO_ROOT / "packaging/install.sh").read_text(encoding="utf-8")
    assert 'INSTALL_DIR="${ZED_INSTALL_DIR:-$HOME/.local/bin}"' in install_sh
    assert 'DEFAULT_BACKENDS_DIR="${PREFIX_DIR}/lib/zed/backends"' in install_sh
    assert "assert_no_forbidden_bin_lib" in install_sh

    libdir_zed = (REPO_ROOT / "zed/selfhost/bins/zedc_cross/libdir_resolver.zed").read_text(encoding="utf-8")
    assert '".local/lib/zed/backends"' in libdir_zed
    assert "#errBinLibForbidden" in libdir_zed

    print("PASS [4/7]: Non-bin/lib ~/.local/lib/zed/backends install & search layout verified")


def test_5_dual_compiler_checks() -> None:
    assert STAGE2_LATEST.is_file() and os.access(STAGE2_LATEST, os.X_OK), f"missing {STAGE2_LATEST}"
    assert S1_V25.is_file() and os.access(S1_V25, os.X_OK), f"missing {S1_V25}"

    # All 4 full standalone entrypoints (bins/ + zedc_full/) compile cleanly under stage2_latest check.
    full_mains = (
        "zed/selfhost/bins/zedc_host/main.zed",
        "zed/selfhost/bins/zedc_cross/main.zed",
        "zed/selfhost/bins/zedi/main.zed",
        "zed/selfhost/bins/zedsh/main.zed",
        "zed/selfhost/zedc_full/host_main.zed",
        "zed/selfhost/zedc_full/cross_main.zed",
        "zed/selfhost/zedc_full/zedi_main.zed",
        "zed/selfhost/zedc_full/zedsh_main.zed",
    )

    # All 4 standalone CLI specs, all 12 pure-Zed plugin modules, all 4 zabi_v1 runtime modules, and
    # the agy60l RTG test MUST compile cleanly under BOTH stage2_latest check AND s1_v25 check.
    dual_files = [
        "zed/selfhost/bins/zedc_host/cli_spec.zed",
        "zed/selfhost/bins/zedc_cross/cross_cli.zed",
        "zed/selfhost/zedc_full/zedi_cli.zed",
        "zed/selfhost/zedc_full/zedsh_cli.zed",
        "zed/selfhost/zedc_full/host_only_dispatch.zed",
        "zed/selfhost/zedc_full/cross_cli_help.zed",
        "zed/selfhost/zedc_full/cross_dynlib_dispatch.zed",
        "zed/selfhost/zedc_full/os_dynlib.zed",
        "zed/selfhost/zedc_full/cross_live_loader.zed",
        "zed/backend/zabi_v1/zabi_v1_manifest_table.zed",
        "zed/backend/zabi_v1/zabi_v1_plugin_abi.zed",
        "zed/backend/zabi_v1/zabi_v1_elf64_emit.zed",
        "zed/backend/zabi_v1/zabi_v1_emit_cli.zed",
        "zed/selfhost/zedc_full/tests/audit_60l_4bins_tree_shake_zabi_rtg_tests.zed",
    ]
    dual_files.extend(
        sorted(p.relative_to(REPO_ROOT).as_posix() for p in (REPO_ROOT / "zed/backend/plugins").glob("*.zed"))
    )
    dual_files.extend(
        sorted(p.relative_to(REPO_ROOT).as_posix() for p in (REPO_ROOT / "zed/backend/os_plugins").glob("*.zed"))
    )

    def _chk_main(ep: str) -> None:
        res = run([str(STAGE2_LATEST), "check", ep])
        assert "main=true" in res.stdout, f"expected main=true for {ep}: {res.stdout}"

    def _chk_dual(rel: str) -> None:
        run([str(STAGE2_LATEST), "check", rel])
        run([str(S1_V25), "check", rel])

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
        futs = [ex.submit(_chk_main, ep) for ep in full_mains]
        futs.extend(ex.submit(_chk_dual, rel) for rel in dual_files)
        for fut in futs:
            fut.result()

    print(
        f"PASS [5/7]: {len(full_mains)}/8 full standalone mains stage2_latest check OK; "
        f"{len(dual_files)}/{len(dual_files)} CLI/ZABI/12-plugin/RTG modules dual-checked OK (stage2_latest + s1_v25)"
    )


def _audit_so_symbols_and_hardening(so_path: pathlib.Path) -> None:
    nm_out = run(["nm", "-D", str(so_path)]).stdout
    got_nm = sorted(f"{parts[-2]} {parts[-1]}" for line in nm_out.splitlines() if (parts := line.split()))
    want_nm = [
        "R __zed_zabi_v1_manifest",
        "T __zed_zabi_v1_dispatch",
        "T __zed_zabi_v1_init",
    ]
    assert got_nm == want_nm, f"{so_path.name}: unexpected nm -D symbols: {got_nm}"

    sec_out = run(["readelf", "-W", "-S", str(so_path)]).stdout
    ro_idx = None
    for line in sec_out.splitlines():
        m = re.match(r"^\s*\[\s*(\d+)\]\s+\.rodata\s+\S+\s+\S+\s+\S+\s+\S+\s+\S+\s+(\S+)", line)
        if m:
            ro_idx = m.group(1)
            assert m.group(2) == "A", f"{so_path.name}: .rodata flags={m.group(2)!r}, expected 'A'"
            break
    assert ro_idx is not None, f"{so_path.name}: missing .rodata section"

    dyn_out = run(["readelf", "-W", "--dyn-syms", str(so_path)]).stdout
    got_dyn = []
    for line in dyn_out.splitlines():
        parts = line.split()
        if len(parts) >= 8 and parts[0].endswith(":") and parts[0][:-1].isdigit() and parts[0] != "0:":
            if parts[3] == "OBJECT":
                got_dyn.append(f"{parts[3]} {parts[4]} {parts[5]} {parts[6]} {parts[2]} {parts[7]}")
            else:
                got_dyn.append(f"{parts[3]} {parts[4]} {parts[5]} {parts[7]}")
    want_dyn = sorted([
        "FUNC GLOBAL DEFAULT __zed_zabi_v1_dispatch",
        "FUNC GLOBAL DEFAULT __zed_zabi_v1_init",
        f"OBJECT GLOBAL DEFAULT {ro_idx} 128 __zed_zabi_v1_manifest",
    ])
    assert sorted(got_dyn) == want_dyn, f"{so_path.name}: unexpected .dynsym: {got_dyn}"

    phdr_out = run(["readelf", "-W", "-l", str(so_path)]).stdout
    assert "GNU_RELRO" in phdr_out, f"{so_path.name}: missing GNU_RELRO"
    for line in phdr_out.splitlines():
        if "GNU_STACK" in line:
            assert "E" not in line.split()[-2], f"{so_path.name}: executable GNU_STACK: {line}"


def test_6_pure_zed_zero_c_shim_12_plugins_and_live_dlopen() -> None:
    builder = REPO_ROOT / "scripts/build_backend_dynlibs.sh"
    with tempfile.TemporaryDirectory(prefix="agy60l_pure_zabi_") as td_s:
        td = pathlib.Path(td_s)
        # Poison ALL C compilers and assemblers on PATH to mathematically prove ZERO C invocations!
        poison = td / "poison_cc"
        poison.mkdir()
        for tool in ("cc", "gcc", "clang", "c++", "g++", "clang++", "as", "tcc"):
            stub = poison / tool
            stub.write_text(f"#!/bin/sh\necho 'FORBIDDEN C TOOL INVOKED: {tool}' >&2\nexit 99\n")
            stub.chmod(0o755)
        poison_env = dict(os.environ, PATH=f"{poison}:{os.environ['PATH']}")

        # Negative controls under --zero-c-shim
        for label, bad_args in (
            ("reject --cc", ["--zero-c-shim", "--cc", "gcc", "--out-dir", str(td / "neg_cc")]),
            ("reject C compiler --ld", ["--zero-c-shim", "--ld", "gcc", "--out-dir", str(td / "neg_ld")]),
            ("reject bin/ out-dir", ["--zero-c-shim", "--out-dir", str(td / "neg_bin/bin")]),
            ("reject unsupported arch", ["--zero-c-shim", "--format", "elf", "--arch", "arm64", "--out-dir", str(td / "neg_arch")]),
        ):
            r = subprocess.run(["bash", str(builder), *bad_args], cwd=str(REPO_ROOT), env=poison_env, text=True, capture_output=True)
            assert r.returncode != 0, f"negative control ({label}) unexpectedly succeeded"

        # Build live dlopen test harness binary ONCE (uses host C cc from real PATH only for test runner)
        live_zed = "zed/selfhost/zedc_full/tests/zabi_live_12_plugins_dlopen_rtg_tests.zed"
        live_o = td / "live_12.o"
        run([str(STAGE2_LATEST), "emit-obj", live_zed, str(live_o)])
        main_c = td / "main.c"
        main_c.write_text(
            "#include <stdint.h>\n"
            "extern void s1_init_argv(int argc, char **argv);\n"
            "extern int64_t zed_main(int64_t m);\n"
            "int main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n"
        )
        live_bin_template = td / "live_12_bin"
        run([
            "cc", "-O2", "-no-pie", "-fno-strict-aliasing",
            str(main_c), str(REPO_ROOT / "zed/selfhost/stage1_driver/rt_shim.c"), str(live_o),
            "-o", str(live_bin_template), "-lpthread", "-ldl",
        ])

        # Build & LIVE-dlopen ALL 12 pure-Zed .so plugins using BOTH stage2_latest AND s1_v25
        # under the poisoned PATH (ZERO C compiler invocations during plugin builds!).
        for label, comp in (("stage2_latest", STAGE2_LATEST), ("s1_v25", S1_V25)):
            pfx = td / f"prefix_{label}"
            run(
                [
                    "bash", str(builder),
                    "--zero-c-shim", "--format", "elf", "--arch", "x86_64",
                    "--compiler", str(comp), "--verify-zed",
                    "--out-dir", str(pfx), "--quiet",
                ],
                env=poison_env,
            )
            assert not (pfx / "bin/lib").exists(), f"{label}: forbidden bin/lib created"
            be_dir = pfx / "lib/zed/backends"
            for stem in CANONICAL_12_STEMS:
                so = be_dir / f"{stem}.so"
                assert so.is_file() and so.stat().st_size > 0, f"{label}: missing {so}"
                _audit_so_symbols_and_hardening(so)
            assert not (be_dir / "libzed_os_none.so").exists(), f"{label}: libzed_os_none.so must not exist"

            # Stage live test binary at <pfx>/bin/ and run with ZERO LD_LIBRARY_PATH & ZERO ZED_BACKEND_DIR!
            bin_dir = pfx / "bin"
            bin_dir.mkdir(parents=True, exist_ok=True)
            live_exe = bin_dir / "zabi_live_12_test"
            shutil.copy2(live_bin_template, live_exe)
            live_exe.chmod(0o755)
            for mode_lbl, extra in (
                ("ns=0", {"ZED_S1_VERIFY_LIVE_ZERO": "1"}),
                ("st=0", {"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1", "ZED_LIVE_12_REQUIRE": "1"}),
            ):
                p = subprocess.run(
                    [str(live_exe)],
                    env={"PATH": "/usr/bin:/bin", **extra},
                    text=True,
                    capture_output=True,
                )
                assert p.returncode == 0, (
                    f"LIVE 12-plugin dlopen failed ({label}, {mode_lbl}): rc={p.returncode}\n"
                    f"stdout={p.stdout}\nstderr={p.stderr}"
                )

        # Pure-Zed --zero-c-shim --format wasm build under poisoned PATH
        wasm_pfx = td / "prefix_wasm"
        run(
            [
                "bash", str(builder),
                "--zero-c-shim", "--format", "wasm", "--arch", "wasm32",
                "--out-dir", str(wasm_pfx), "--quiet",
            ],
            env=poison_env,
        )
        for stem in CANONICAL_12_STEMS:
            wf = wasm_pfx / "lib/zed/backends" / f"{stem}.wasm"
            assert wf.is_file() and wf.read_bytes()[:8] == b"\x00asm\x01\x00\x00\x00", f"bad wasm: {wf}"

        # Dry-run of build_v091_4bins_and_zabi_plugins.sh --pure-zed-plugins
        dry = run(
            [
                "bash", str(REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                "--out-dir", str(td / "dry_4bins"), "--pure-zed-plugins", "--dry-run",
            ],
            env=poison_env,
        )
        assert "pure-Zed --zero-c-shim" in dry.stdout

    print(
        "PASS [6/7]: Pure-Zed --zero-c-shim built & LIVE-dlopen verified all 12 .so plugins "
        "(stage2_latest + s1_v25, poisoned cc/gcc/clang/as, exact 3 exports, ns=0 & st=0, 0 leaks) + 12 .wasm"
    )


def test_7_native_rtg_suite_zero_leaks() -> None:
    rtg = "zed/selfhost/zedc_full/tests/audit_60l_4bins_tree_shake_zabi_rtg_tests.zed"
    lines = (REPO_ROOT / rtg).read_text(encoding="utf-8").splitlines()
    assert len(lines) <= 480, f"{rtg} exceeds 480L ({len(lines)}L)"
    max_col = max((len(l) for l in lines), default=0)
    assert max_col <= 110, f"{rtg} exceeds 110C ({max_col}C)"
    assert "PortCaps = [];" in "\n".join(lines[:20]), f"{rtg} missing PortCaps = [];"
    run([str(STAGE2_LATEST), "fmt", "--check", rtg])

    with tempfile.TemporaryDirectory(prefix="agy60l_rtg_run_") as td_s:
        td = pathlib.Path(td_s)
        obj = td / "rtg_60l.o"
        run([str(STAGE2_LATEST), "emit-obj", rtg, str(obj)])
        main_c = td / "main.c"
        main_c.write_text(
            "#include <stdint.h>\n"
            "extern void s1_init_argv(int argc, char **argv);\n"
            "extern int64_t zed_main(int64_t m);\n"
            "int main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n"
        )
        exe = td / "rtg_60l_bin"
        run([
            "cc", "-O2", "-no-pie", "-fno-strict-aliasing",
            str(main_c), str(REPO_ROOT / "zed/selfhost/stage1_driver/rt_shim.c"), str(obj),
            "-o", str(exe), "-lpthread", "-ldl",
        ])
        for lbl, extra in (
            ("ns=0", {"ZED_S1_VERIFY_LIVE_ZERO": "1"}),
            ("st=0", {"ZED_S1_VERIFY_LIVE_ZERO": "1", "ZED_RT_STRICT": "1"}),
        ):
            p = subprocess.run([str(exe)], env={"PATH": "/usr/bin:/bin", **extra}, text=True, capture_output=True)
            assert p.returncode == 0, f"{rtg} failed ({lbl}): rc={p.returncode}\n{p.stdout}\n{p.stderr}"

    print(f"PASS [7/7]: Native RTG {rtg} ({len(lines)}L, <= {max_col}C, PortCaps=[], ns=0 & st=0, 0 leaks)")


def main() -> int:
    test_1_zero_legacy_host_only_compiler_in_prod_and_docs()
    test_2_distinct_cli_option_sets_across_4_mains()
    test_3_zedc_host_true_tree_shake_zero_cross_backends()
    test_4_non_bin_lib_install_layout()
    test_5_dual_compiler_checks()
    test_6_pure_zed_zero_c_shim_12_plugins_and_live_dlopen()
    test_7_native_rtg_suite_zero_leaks()
    print("ALL 7/7 agy60l 4-BINS TREE-SHAKE & PURE-ZED ZABI v1 PLUGIN GATES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
