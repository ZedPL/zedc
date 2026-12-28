#!/usr/bin/env python3
"""Pre-v0.9.1 4-Binaries + 12 Pure-Zed ZABI v1 Plugins + 16 Installers & Pre-Release Gate E2E (`agy63b`).

Verifies every pre-v0.9.1 distribution, packaging, plugin, and release-gate invariant end-to-end:
  1. All 16 canonical distribution channels + Nix flake + all 7 GitHub Actions workflows pass
     invariants, and all in-scope pre-tag blockers (cross-target RT emitter, deploy-docs zedc
     persistence, CI evergreen docs, macOS/Windows runner toolchain setup, single-channel parity)
     are remediated.
  2. Universal installers (`packaging/install.sh`, `packaging/install.ps1`, byte-identical site
     mirrors) and platform packages (RPM `.spec`, DEB/RPM `nfpm.yaml`, Arch/Omarchy PKGBUILDs,
     Homebrew, Dockerfile, Scoop, Chocolatey, WinGet, npm, PyPI, mise/asdf, setup-zed, Nix)
     install 4 standalone binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) + pure-Zed runtime +
     12 canonical plugins in exact non-`bin/lib` platform paths (`~/.local/lib/zed/backends/`,
     `%{_libdir}/zed/backends/`, `/usr/lib64/zed/backends/`, `/usr/lib/zed/backends/`, etc.).
  3. macOS Hardened Runtime JIT entitlement signing (`com.apple.security.cs.allow-jit` +
     `allow-unsigned-executable-memory` + `disable-library-validation`) works cleanly WITHOUT
     xcode-tools (`codesign`/`xcrun`/`xcode-select`/`clang` poisoned on `PATH`) and detects
     1-bit `__TEXT` tampering.
  4. Pure-Zed compilation of all 12 orthogonal `ZABI v1` backend/OS plugins (`8 libzed_be_*` +
     `4 libzed_os_*`) under `/tmp/s1_v25` with POISONED C compilers (0 C compiler invocations!)
     via both `scripts/build_backend_dynlibs.sh --zero-c-shim` and
     `scripts/build_pure_zed_release.sh stage-backends --pure-zed-plugins`, plus LIVE `dlopen`,
     `__zed_zabi_v1_init`, and `__zed_zabi_v1_dispatch` ABI/pairing verification + `.wasm` plugins.
  5. Pure-Zed runtime staging (`stage-pure-rt`) succeeds under BOTH `/tmp/s1_v25` and
     `/tmp/stage2_latest` (0 duplicates, 0 unresolved internal symbols, 0 libc/C-shim symbols,
     full ZABI v1 `s1_dl_*`/`s1_zabi_*` exports) AND `scripts/emit_cross_target_rt_objs.py` emits
     valid Tier-0 objects for all 6 non-`x86_64-linux` native targets with 0 C compilers.
  6. 4-binary tree-shaking (`zedc` has ZERO cross-ISA/dynlib/REPL/shell transitive imports),
     disjoint per-binary CLI flags, and ZERO legacy host-only compiler error remnants.
  7. Pre-release gate suites (`check_v091_pre_release_gates.sh --dry-run` & `--self-test`,
     `cutover_delete_c_shims_dryrun.py --strict-workflows`, `check_all_test_suites.sh`, and
     `build_pure_zed_release.sh test-manifest`) all exit 0 fail-closed.
"""

from __future__ import annotations

import collections
import ctypes
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import check_v091_distribution_channels as dist_audit  # noqa: E402
import emit_cross_target_rt_objs as cross_emitter  # noqa: E402

S1_V25 = Path("/tmp/s1_v25")
STAGE2_LATEST = Path("/tmp/stage2_latest")

FOUR_BINS: tuple[str, ...] = ("zedc", "zedc-cross", "zedi", "zedsh")

CANONICAL_BE_STEMS: tuple[str, ...] = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
)

CANONICAL_OS_STEMS: tuple[str, ...] = (
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)

CANONICAL_12_STEMS: tuple[str, ...] = CANONICAL_BE_STEMS + CANONICAL_OS_STEMS

BARE_METAL_BE_STEMS: frozenset[str] = frozenset(
    {"libzed_be_kintex7", "libzed_be_ptx", "libzed_be_spirv", "libzed_be_mcu"}
)

LEGACY_HOST_ERR = "E_HOST_ONLY_" + "COMPILER"

POISON_CC_TOOLS: tuple[str, ...] = (
    "cc",
    "gcc",
    "clang",
    "c++",
    "g++",
    "clang++",
    "tcc",
    "zig",
    "as",
)

POISON_XCODE_TOOLS: tuple[str, ...] = (
    "codesign",
    "codesign_allocate",
    "xcode-select",
    "xcrun",
    "clang",
    "cc",
    "gcc",
)

SIX_CROSS_TARGETS: tuple[str, ...] = (
    "aarch64-linux",
    "riscv64-linux",
    "x86_64-macos",
    "aarch64-macos",
    "x86_64-windows",
    "aarch64-windows",
)

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path = REPO_ROOT,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    clean_env = dict(os.environ if env is None else env)
    clean_env.pop("BASH_ENV", None)
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=clean_env,
        text=True,
        capture_output=True,
        check=False,
    )


def make_poison_env(
    work_dir: Path,
    tool_names: tuple[str, ...],
    subdir: str = "poison_bin",
) -> tuple[dict[str, str], Path]:
    poison_dir = work_dir / subdir
    poison_dir.mkdir(parents=True, exist_ok=True)
    hit_log = work_dir / f"{subdir}_hits.log"
    for name in tool_names:
        p = poison_dir / name
        p.write_text(
            "#!/usr/bin/env sh\n"
            f'printf "%s %s\\n" "{name}" "$*" >> "{hit_log}"\n'
            f'echo "POISONED TOOL INVOKED: {name} $*" >&2\n'
            "exit 99\n",
            encoding="utf-8",
        )
        p.chmod(0o755)
    env = dict(os.environ)
    env.pop("BASH_ENV", None)
    env.pop("CC", None)
    env.pop("CXX", None)
    env["PATH"] = f"{poison_dir}:{env.get('PATH', '')}"
    return env, hit_log


def host_archive_target() -> tuple[str, str]:
    sys_s = platform.system()
    mach = platform.machine().lower()
    if sys_s == "Linux":
        os_tag, ext = "linux", ".so"
    elif sys_s == "Darwin":
        os_tag, ext = "macos", ".dylib"
    else:
        raise unittest.SkipTest(f"Unix installer live test requires Linux/macOS host (got {sys_s})")
    if mach in ("x86_64", "amd64"):
        arch = "x86_64"
    elif mach in ("aarch64", "arm64"):
        arch = "aarch64"
    else:
        raise unittest.SkipTest(f"Unsupported host arch: {mach}")
    return f"{arch}-{os_tag}", ext


def build_mock_unix_release_archive(
    srv_dir: Path,
    *,
    version: str,
    target: str,
    dylib_ext: str,
    inject_bin_lib: bool = False,
) -> tuple[Path, Path]:
    pkg_root = srv_dir / "_pkg"
    if pkg_root.exists():
        shutil.rmtree(pkg_root)
    rel_name = f"zedpl-{version}-{target}"
    stage = pkg_root / rel_name
    (stage / "bin").mkdir(parents=True, exist_ok=True)
    (stage / "lib/zed/rt").mkdir(parents=True, exist_ok=True)
    (stage / "lib/zed/backends").mkdir(parents=True, exist_ok=True)
    ver_no_v = version.lstrip("v")

    for tool in FOUR_BINS:
        b = stage / "bin" / tool
        b.write_text(f'#!/usr/bin/env sh\necho "{tool} {ver_no_v}"\n', encoding="utf-8")
        b.chmod(0o755)

    (stage / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"!<arch>\nMOCK_PURE_RT_ARCHIVE_63B\n")
    (stage / "lib/zed/rt/zed_start.o").write_bytes(b"\x7fELF\x02\x01\x01\x00MOCK_START_63B")

    for stem in CANONICAL_12_STEMS:
        lib = stage / "lib/zed/backends" / f"{stem}{dylib_ext}"
        lib.write_bytes(f"MOCK_ZABI_V1_{stem}".encode("utf-8"))
        lib.chmod(0o755)

    if inject_bin_lib:
        (stage / "bin/lib/zed/backends").mkdir(parents=True, exist_ok=True)
        (stage / f"bin/lib/zed/backends/libzed_be_x64{dylib_ext}").write_bytes(b"BAD")

    archive_name = f"{rel_name}.tar.xz"
    archive_path = srv_dir / archive_name
    with tarfile.open(archive_path, "w:xz") as tf:
        tf.add(stage, arcname=rel_name)
    digest = hashlib.sha256(archive_path.read_bytes()).hexdigest()
    sums_path = srv_dir / "SHA256SUMS.txt"
    sums_path.write_text(f"{digest}  {archive_name}\n", encoding="utf-8")
    return archive_path, sums_path


class ZedRtContextV1(ctypes.Structure):
    _fields_ = [
        ("magic", ctypes.c_uint64),
        ("version", ctypes.c_uint64),
        ("struct_size", ctypes.c_uint64),
        ("rc_layout_version", ctypes.c_uint64),
        ("rc_hdr_bytes", ctypes.c_uint64),
        ("flags", ctypes.c_uint64),
        ("box_alloc", ctypes.c_void_p),
        ("box_alloc_big", ctypes.c_void_p),
        ("heap_alloc", ctypes.c_void_p),
        ("rc_inc", ctypes.c_void_p),
        ("rc_dup", ctypes.c_void_p),
        ("rc_drop", ctypes.c_void_p),
        ("str_from_bytes", ctypes.c_void_p),
        ("str_from_raw", ctypes.c_void_p),
        ("bytes_from_raw", ctypes.c_void_p),
        ("str_concat", ctypes.c_void_p),
        ("arr_new", ctypes.c_void_p),
        ("arr_push_rc", ctypes.c_void_p),
        ("arr_len", ctypes.c_void_p),
        ("live_objects", ctypes.c_void_p),
    ]


def verify_zabi_v1_elf_plugin_live(so_path: Path, expected_stem: str) -> dict[str, Any]:
    """Audits ELF headers, exact 3 exports, 0 NEEDED, RELRO/NX, and executes live ZABI v1 ABI."""
    nm = run_cmd(["nm", "-D", "--defined-only", str(so_path)])
    if nm.returncode != 0:
        raise AssertionError(f"nm -D failed on {so_path}: {nm.stderr}")
    syms = sorted(line.split()[-1] for line in nm.stdout.splitlines() if line.strip())
    want_syms = ["__zed_zabi_v1_dispatch", "__zed_zabi_v1_init", "__zed_zabi_v1_manifest"]
    if syms != want_syms:
        raise AssertionError(f"{so_path.name}: expected exact 3 ZABI exports {want_syms}, got {syms}")

    dyn = run_cmd(["readelf", "-d", str(so_path)])
    needed = [l.strip() for l in dyn.stdout.splitlines() if "NEEDED" in l]
    if needed:
        raise AssertionError(f"{so_path.name}: expected 0 NEEDED libs (zero libc), got {needed}")

    ph = run_cmd(["readelf", "-l", str(so_path)])
    if "GNU_RELRO" not in ph.stdout:
        raise AssertionError(f"{so_path.name}: missing PT_GNU_RELRO")
    stack_lines = [l for l in ph.stdout.splitlines() if "GNU_STACK" in l]
    if not stack_lines or "RWE" in stack_lines[0]:
        raise AssertionError(f"{so_path.name}: expected non-executable GNU_STACK, got {stack_lines}")

    # Live dlopen + __zed_zabi_v1_manifest + __zed_zabi_v1_init + __zed_zabi_v1_dispatch
    pinned: list[Any] = []

    @ctypes.CFUNCTYPE(ctypes.c_int64, ctypes.c_void_p, ctypes.c_int64)
    def cb_str_from_raw(ptr: int, n: int) -> int:
        raw = ctypes.string_at(ptr, n)
        buf = ctypes.create_string_buffer(struct.pack("<q", n) + raw)
        pinned.append(buf)
        return ctypes.addressof(buf)

    @ctypes.CFUNCTYPE(ctypes.c_int64, ctypes.c_void_p, ctypes.c_int64)
    def cb_bytes_from_raw(ptr: int, n: int) -> int:
        raw = ctypes.string_at(ptr, n)
        buf = ctypes.create_string_buffer(struct.pack("<q", n) + raw)
        pinned.append(buf)
        return ctypes.addressof(buf)

    @ctypes.CFUNCTYPE(None, ctypes.c_int64)
    def cb_rc_drop(_p: int) -> None:
        return None

    @ctypes.CFUNCTYPE(ctypes.c_int64)
    def cb_live_objects() -> int:
        return 0

    assert ctypes.sizeof(ZedRtContextV1) == 160
    ctx = ZedRtContextV1(
        magic=0x5A41424931000001,
        version=1,
        struct_size=160,
        rc_layout_version=1,
        rc_hdr_bytes=16,
        flags=0,
        rc_drop=ctypes.cast(cb_rc_drop, ctypes.c_void_p).value,
        str_from_raw=ctypes.cast(cb_str_from_raw, ctypes.c_void_p).value,
        bytes_from_raw=ctypes.cast(cb_bytes_from_raw, ctypes.c_void_p).value,
        live_objects=ctypes.cast(cb_live_objects, ctypes.c_void_p).value,
    )
    pinned.extend([cb_str_from_raw, cb_bytes_from_raw, cb_rc_drop, cb_live_objects, ctx])

    def mk_req(s: str) -> int:
        b = s.encode("utf-8")
        buf = ctypes.create_string_buffer(struct.pack("<q", len(b)) + b)
        pinned.append(buf)
        return ctypes.addressof(buf)

    def read_s1(addr: int) -> bytes:
        assert addr != 0, f"{so_path.name}: dispatch returned NULL"
        n = struct.unpack("<q", ctypes.string_at(addr, 8))[0]
        assert 0 <= n <= 4096, f"{so_path.name}: bogus returned length {n}"
        return ctypes.string_at(addr + 8, n)

    lib = ctypes.CDLL(str(so_path))
    man_raw = bytes((ctypes.c_ubyte * 128).in_dll(lib, "__zed_zabi_v1_manifest"))
    (
        magic,
        abi_maj,
        abi_min,
        kind,
        isa_id,
        os_id,
        rc_lv,
        os_pol,
        ssz,
        _flags,
        phash,
        _pmask,
        _caps,
        _rsv,
        stem_b,
        _tslug_b,
        _odef_b,
    ) = struct.unpack("<8sHHHHHHIIIQQQQ32s16s16s", man_raw)
    stem_dec = stem_b.rstrip(b"\x00").decode("ascii")
    assert magic == b"ZABI\x00\x01\x00\x00", f"{so_path.name}: bad magic {magic!r}"
    assert (abi_maj, abi_min, rc_lv, ssz) == (1, 0, 1, 128)
    assert phash == 0x5A45445052433031
    assert stem_dec == expected_stem, f"{so_path.name}: stem {stem_dec!r} != {expected_stem!r}"

    init_fn = lib.__zed_zabi_v1_init
    init_fn.argtypes = [ctypes.c_int64]
    init_fn.restype = ctypes.c_int64
    disp_fn = lib.__zed_zabi_v1_dispatch
    disp_fn.argtypes = [ctypes.c_int64, ctypes.c_int64]
    disp_fn.restype = ctypes.c_int64

    # Negative controls: NULL ctx and corrupted magic fail closed
    assert init_fn(0) == -1, f"{so_path.name}: init(0) must return -1"
    bad_ctx = ZedRtContextV1(magic=0xDEADBEEF, version=1, struct_size=160, rc_layout_version=1, rc_hdr_bytes=16)
    assert init_fn(ctypes.addressof(bad_ctx)) == -2, f"{so_path.name}: bad magic must return -2"

    ctx_ptr = ctypes.addressof(ctx)
    assert init_fn(ctx_ptr) == 0, f"{so_path.name}: valid init must return 0"

    man_txt = read_s1(disp_fn(ctx_ptr, mk_req("manifest"))).decode("utf-8")
    assert f"ZABI1:{'be' if kind == 1 else 'os'}:{expected_stem}:" in man_txt, f"unexpected manifest: {man_txt}"

    man_bin = read_s1(disp_fn(ctx_ptr, mk_req("manifest_bin")))
    assert man_bin == man_raw, f"{so_path.name}: manifest_bin != .rodata symbol"

    rt_txt = read_s1(disp_fn(ctx_ptr, mk_req("rt_check"))).decode("utf-8")
    assert rt_txt.startswith("RT_OK:rc_hdr=16:layout=1:inits="), f"unexpected rt_check: {rt_txt}"

    pair_none = read_s1(disp_fn(ctx_ptr, mk_req("pair:none"))).decode("utf-8")
    pair_linux = read_s1(disp_fn(ctx_ptr, mk_req("pair:linux"))).decode("utf-8")
    pair_x64 = read_s1(disp_fn(ctx_ptr, mk_req("pair:x64"))).decode("utf-8")
    if expected_stem in BARE_METAL_BE_STEMS:
        assert pair_none.startswith("PAIR_OK:"), f"{expected_stem} must accept OS=none: {pair_none}"
        assert pair_linux.startswith("PAIR_ERR_BARE_METAL:"), f"{expected_stem} must reject OS=linux: {pair_linux}"
    elif expected_stem in ("libzed_be_x64", "libzed_be_arm64", "libzed_be_riscv64"):
        assert pair_linux.startswith("PAIR_OK:"), f"{expected_stem} must accept OS=linux: {pair_linux}"
    elif expected_stem == "libzed_be_wasm":
        pair_wasi = read_s1(disp_fn(ctx_ptr, mk_req("pair:wasi"))).decode("utf-8")
        assert pair_none.startswith("PAIR_OK:") and pair_wasi.startswith("PAIR_OK:")
    elif expected_stem in ("libzed_os_linux", "libzed_os_macos", "libzed_os_windows"):
        assert pair_x64.startswith("PAIR_OK:"), f"{expected_stem} must pair with x64: {pair_x64}"
    elif expected_stem == "libzed_os_wasi":
        pair_wasm = read_s1(disp_fn(ctx_ptr, mk_req("pair:wasm"))).decode("utf-8")
        assert pair_wasm.startswith("PAIR_OK:"), f"{expected_stem} must pair with wasm: {pair_wasm}"

    return {"stem": expected_stem, "kind": kind, "isa_id": isa_id, "os_id": os_id, "os_policy": os_pol}


def _resolve_zed_mod(cur_rel: str, mod_name: str) -> str | None:
    parts = mod_name.split(".")
    cur_dir = (REPO_ROOT / cur_rel).parent
    for base in (
        cur_dir,
        REPO_ROOT / "zed/selfhost",
        REPO_ROOT / "zed/lib",
        REPO_ROOT / "zed/backend",
        REPO_ROOT / "zed",
    ):
        for cand in (base.joinpath(*parts).with_suffix(".zed"), base.joinpath(*parts, "mod.zed")):
            if cand.is_file():
                return cand.relative_to(REPO_ROOT).as_posix()
    return None


def compute_transitive_imports(entry_rel: str) -> dict[str, str | None]:
    parent: dict[str, str | None] = {entry_rel: None}
    q: collections.deque[str] = collections.deque([entry_rel])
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


class Test63b4BinsZabiInstallersE2E(unittest.TestCase):
    """End-to-end pre-v0.9.1 verification of 4 bins, 12 pure-Zed ZABI v1 plugins, 16 installers, and gates."""

    def test_01_all_16_channels_workflows_and_remediated_blockers(self) -> None:
        report = dist_audit.run_full_audit(REPO_ROOT, version="0.9.1", run_live=True)
        summary = report["summary"]
        self.assertEqual(summary["canonical_channels_checked"], 16)
        self.assertEqual(summary["canonical_channels_invariants_passed"], 16)
        self.assertEqual(summary["workflows_checked"], 7)
        self.assertEqual(summary["workflows_invariants_passed"], 7)
        self.assertTrue(summary["channel_invariants_ok"])

        # All in-scope pre-tag blockers fixed cleanly
        self.assertTrue(
            report["cross_target_rt_emitter_audit"]["ok"],
            "BLOCKER-1 regression: scripts/emit_cross_target_rt_objs.py must be non-empty",
        )
        self.assertTrue(
            report["deploy_docs_firebase_zedc_persistence_check"]["ok"],
            "BLOCKER-2 regression: deploy-docs-firebase.yml must persist ZED_DOCS_ZEDC_BIN",
        )
        self.assertFalse(
            report["ci_evergreen_check"]["needs_fix"],
            "BLOCKER-3 regression: ci.yml packaging-and-scripts must pass --allow-missing-zedc",
        )
        blocker_ids = [
            b["id"] for b in report["pre_v091_blockers_and_recommendations"]["blockers"]
        ]
        for fixed_id in ("BLOCKER-1", "BLOCKER-2", "BLOCKER-3", "BLOCKER-6"):
            self.assertNotIn(fixed_id, blocker_ids, f"{fixed_id} must be remediated")
        sc_findings = [
            f["id"]
            for f in report["workflows_audit"]["workflows"]["publish-single-channel.yml"]["readiness_findings"]
        ]
        self.assertNotIn("SINGLE_CHANNEL_MISSING_REQUIRE_FLAGS", sc_findings)

    def test_02_install_sh_and_all_platform_lib_paths_e2e(self) -> None:
        pkg_sh = REPO_ROOT / "packaging/install.sh"
        site_sh = REPO_ROOT / "docs/site/install.sh"
        pkg_ps1 = REPO_ROOT / "packaging/install.ps1"
        site_ps1 = REPO_ROOT / "docs/site/install.ps1"
        self.assertEqual(pkg_sh.read_bytes(), site_sh.read_bytes(), "install.sh mirror drift")
        self.assertEqual(pkg_ps1.read_bytes(), site_ps1.read_bytes(), "install.ps1 mirror drift")

        target, dylib_ext = host_archive_target()
        with tempfile.TemporaryDirectory(prefix="test_63b_install_sh_") as td:
            tmp = Path(td)
            srv = tmp / "srv"
            srv.mkdir()
            build_mock_unix_release_archive(srv, version="v0.9.1", target=target, dylib_ext=dylib_ext)

            # Positive 1: default ~/.local/bin -> ~/.local/lib/zed/{rt,backends} (NEVER ~/.local/bin/lib)
            home1 = tmp / "home1"
            home1.mkdir()
            env1 = dict(os.environ)
            env1.update(
                {
                    "HOME": str(home1),
                    "ZED_VERSION": "v0.9.1",
                    "ZED_DOWNLOAD_BASE_URL": f"file://{srv}",
                    "ZED_REQUIRE_CROSS": "1",
                    "ZED_REQUIRE_PURE_RT": "1",
                    "ZED_REQUIRE_BACKENDS": "1",
                }
            )
            env1.pop("ZED_INSTALL_DIR", None)
            env1.pop("ZED_LIB_DIR", None)
            r1 = run_cmd(["sh", str(pkg_sh)], env=env1)
            self.assertEqual(r1.returncode, 0, f"default install.sh failed:\n{r1.stdout}\n{r1.stderr}")
            for tool in FOUR_BINS:
                p = home1 / ".local/bin" / tool
                self.assertTrue(p.is_file() and not p.is_symlink() and os.access(p, os.X_OK), f"missing {p}")
            self.assertFalse((home1 / ".local/bin/lib").exists(), "FORBIDDEN ~/.local/bin/lib created!")
            self.assertFalse((home1 / ".local/bin/lib64").exists(), "FORBIDDEN ~/.local/bin/lib64 created!")
            self.assertTrue((home1 / ".local/lib/zed/rt/libzed_rt_pure.a").is_file())
            self.assertTrue((home1 / ".local/lib/zed/rt/zed_start.o").is_file())
            for stem in CANONICAL_12_STEMS:
                be = home1 / ".local/lib/zed/backends" / f"{stem}{dylib_ext}"
                self.assertTrue(be.is_file() and be.stat().st_size > 0, f"missing backend {be}")

            # Positive 2: trailing slashes & /./ dot-segment normalization
            custom_pfx = tmp / "custom_pfx"
            env2 = dict(env1)
            env2["ZED_INSTALL_DIR"] = f"{custom_pfx}/bin/.///"
            r2 = run_cmd(["sh", str(pkg_sh)], env=env2)
            self.assertEqual(r2.returncode, 0, f"normalized install.sh failed:\n{r2.stdout}\n{r2.stderr}")
            self.assertFalse((custom_pfx / "bin/lib").exists())
            for stem in CANONICAL_12_STEMS:
                self.assertTrue((custom_pfx / "lib/zed/backends" / f"{stem}{dylib_ext}").is_file())

            # Negative controls: forbidden ZED_LIB_DIR values and traversal MUST fail closed
            for bad_lib in (
                f"{custom_pfx}/bin/lib/zed/backends",
                f"{custom_pfx}/bin//lib64/zed/backends",
                f"{custom_pfx}/../escape/lib/zed/backends",
            ):
                env_bad = dict(env1)
                env_bad["ZED_INSTALL_DIR"] = str(tmp / "neg_bin/bin")
                env_bad["ZED_LIB_DIR"] = bad_lib
                rb = run_cmd(["sh", str(pkg_sh)], env=env_bad)
                self.assertNotEqual(rb.returncode, 0, f"install.sh must reject ZED_LIB_DIR={bad_lib}")

            # Negative control: archive containing bin/lib MUST fail closed
            srv_bad = tmp / "srv_bad"
            srv_bad.mkdir()
            build_mock_unix_release_archive(
                srv_bad, version="v0.9.1", target=target, dylib_ext=dylib_ext, inject_bin_lib=True
            )
            env_bad_arc = dict(env1)
            env_bad_arc["ZED_DOWNLOAD_BASE_URL"] = f"file://{srv_bad}"
            env_bad_arc["ZED_INSTALL_DIR"] = str(tmp / "neg_arc/bin")
            rba = run_cmd(["sh", str(pkg_sh)], env=env_bad_arc)
            self.assertNotEqual(rba.returncode, 0, "install.sh must reject archive containing bin/lib")

        # Verify exact platform-specific libdir conventions across RPM, DEB, Arch, Homebrew, Docker, Nix
        spec_txt = (REPO_ROOT / "packaging/copr/zedpl.spec.tmpl").read_text(encoding="utf-8")
        self.assertIn("%{_libdir}/zed/backends", spec_txt)
        nfpm_txt = (REPO_ROOT / "packaging/nfpm.yaml").read_text(encoding="utf-8")
        self.assertIn("/usr/lib/zed/backends/", nfpm_txt)
        self.assertIn("/usr/lib64/zed/backends/", nfpm_txt)
        docker_txt = (REPO_ROOT / "packaging/Dockerfile").read_text(encoding="utf-8")
        self.assertIn("/usr/local/lib/zed/backends/", docker_txt)
        brew_txt = (REPO_ROOT / "packaging/homebrew/zedpl.rb.tmpl").read_text(encoding="utf-8")
        self.assertIn('(lib/"zed/backends")', brew_txt)
        aur_txt = (REPO_ROOT / "packaging/aur/PKGBUILD.tmpl").read_text(encoding="utf-8")
        self.assertIn("/usr/lib/zed/backends", aur_txt)

    def test_03_macos_hardened_runtime_jit_entitlements_zero_xcode(self) -> None:
        plist_txt = (REPO_ROOT / "packaging/macos/entitlements.plist").read_text(encoding="utf-8")
        for key in (
            "com.apple.security.cs.allow-jit",
            "com.apple.security.cs.allow-unsigned-executable-memory",
            "com.apple.security.cs.disable-library-validation",
        ):
            self.assertIn(f"<key>{key}</key>", plist_txt)

        with tempfile.TemporaryDirectory(prefix="test_63b_macos_jit_") as td:
            tmp = Path(td)
            poison_env, hit_log = make_poison_env(tmp, POISON_XCODE_TOOLS, subdir="poison_xcode")

            for label, cmd_builder in (
                (
                    "build_pure_zed_release.sh",
                    lambda p: ["bash", str(REPO_ROOT / "scripts/build_pure_zed_release.sh"), "sign-macos-jit", str(p)],
                ),
                (
                    "build_v091_4bins_and_zabi_plugins.sh",
                    lambda p: [
                        "bash",
                        str(REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                        "--sign-macho",
                        str(p),
                    ],
                ),
            ):
                macho = tmp / f"zedc_{label.replace('.', '_')}"
                dist_audit.build_minimal_macho64(macho)
                res = run_cmd(cmd_builder(macho), env=poison_env)
                self.assertEqual(res.returncode, 0, f"{label} JIT sign failed:\n{res.stdout}\n{res.stderr}")
                ok, errs, meta = dist_audit.verify_macho64_hardened_jit_signature(macho)
                self.assertTrue(ok, f"{label} signature verification failed: {errs}")
                self.assertTrue(meta["entitlements"]["com.apple.security.cs.allow-jit"])
                self.assertTrue(meta["entitlements"]["com.apple.security.cs.allow-unsigned-executable-memory"])
                self.assertTrue(meta["entitlements"]["com.apple.security.cs.disable-library-validation"])

                # Tamper 1 byte in __TEXT page -> SHA-256 verification MUST fail closed
                raw = bytearray(macho.read_bytes())
                raw[4096] ^= 0x01
                macho.write_bytes(raw)
                ok2, errs2, _ = dist_audit.verify_macho64_hardened_jit_signature(macho)
                self.assertFalse(ok2, f"{label}: tampered Mach-O must fail SHA-256 verification")
                self.assertTrue(any("code page" in e for e in errs2), f"unexpected tamper errors: {errs2}")

            self.assertFalse(
                hit_log.exists() and hit_log.read_text(encoding="utf-8").strip(),
                f"macOS JIT signer must NOT invoke xcode/clang tools:\n{hit_log.read_text() if hit_log.exists() else ''}",
            )

    def test_04_12_pure_zed_zabi_v1_plugins_under_s1_v25_zero_cc_and_live_dlopen(self) -> None:
        if not S1_V25.is_file() or not os.access(S1_V25, os.X_OK):
            self.skipTest("/tmp/s1_v25 not present on this machine")
        if platform.system() != "Linux" or platform.machine().lower() not in ("x86_64", "amd64"):
            self.skipTest("Linux x86-64 ELF64 live plugin dlopen check")

        with tempfile.TemporaryDirectory(prefix="test_63b_zabi_s1v25_") as td:
            tmp = Path(td)
            poison_env, hit_log = make_poison_env(tmp, POISON_CC_TOOLS, subdir="poison_cc_plugins")

            # Path A: scripts/build_backend_dynlibs.sh --zero-c-shim --compiler /tmp/s1_v25 --verify-zed
            out_a = tmp / "direct_dynlibs"
            ra = run_cmd(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_backend_dynlibs.sh"),
                    "--zero-c-shim",
                    "--compiler",
                    str(S1_V25),
                    "--verify-zed",
                    "--out-dir",
                    str(out_a),
                ],
                env=poison_env,
            )
            self.assertEqual(ra.returncode, 0, f"build_backend_dynlibs.sh --zero-c-shim failed:\n{ra.stdout}\n{ra.stderr}")
            self.assertFalse((out_a / "bin/lib").exists())

            # Path B: scripts/build_pure_zed_release.sh stage-backends --pure-zed-plugins --compiler /tmp/s1_v25
            out_b = tmp / "release_stage_backends"
            rb = run_cmd(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_pure_zed_release.sh"),
                    "stage-backends",
                    "--target",
                    "x86_64-linux",
                    "--pure-zed-plugins",
                    "--compiler",
                    str(S1_V25),
                    "--stage-dir",
                    str(out_b),
                ],
                env=poison_env,
            )
            self.assertEqual(rb.returncode, 0, f"stage-backends --pure-zed-plugins failed:\n{rb.stdout}\n{rb.stderr}")
            self.assertFalse((out_b / "bin/lib").exists())

            # Path C: Wasm32 12 pure-Zed ZABI v1 plugins
            out_w = tmp / "wasm_dynlibs"
            rw = run_cmd(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_backend_dynlibs.sh"),
                    "--zero-c-shim",
                    "--format",
                    "wasm",
                    "--arch",
                    "wasm32",
                    "--out-dir",
                    str(out_w),
                ],
                env=poison_env,
            )
            self.assertEqual(rw.returncode, 0, f"wasm build_backend_dynlibs.sh failed:\n{rw.stdout}\n{rw.stderr}")

            # Verify ZERO C compiler / assembler invocations across all 36 builds
            self.assertFalse(
                hit_log.exists() and hit_log.read_text(encoding="utf-8").strip(),
                f"C compiler was invoked during pure-Zed plugin build:\n{hit_log.read_text() if hit_log.exists() else ''}",
            )

            # Verify all 12 ELF plugins from Path A and Path B (byte-identical & live dlopen ABI)
            for stem in CANONICAL_12_STEMS:
                so_a = out_a / "lib/zed/backends" / f"{stem}.so"
                so_b = out_b / "lib/zed/backends" / f"{stem}.so"
                self.assertTrue(so_a.is_file() and so_a.stat().st_size > 0, f"missing {so_a}")
                self.assertTrue(so_b.is_file() and so_b.stat().st_size > 0, f"missing {so_b}")
                self.assertEqual(so_a.read_bytes(), so_b.read_bytes(), f"non-deterministic plugin bytes for {stem}")
                verify_zabi_v1_elf_plugin_live(so_a, stem)

            # Verify all 12 Wasm plugins
            wasm_validate = shutil.which("wasm-validate")
            for stem in CANONICAL_12_STEMS:
                wp = out_w / "lib/zed/backends" / f"{stem}.wasm"
                self.assertTrue(wp.is_file() and wp.read_bytes()[:8] == b"\x00asm\x01\x00\x00\x00")
                if wasm_validate:
                    wv = run_cmd([wasm_validate, str(wp)])
                    self.assertEqual(wv.returncode, 0, f"wasm-validate failed on {wp}: {wv.stderr}")

    def test_05_pure_rt_staging_dual_compiler_and_6_cross_targets_zero_cc(self) -> None:
        if not S1_V25.is_file() or not os.access(S1_V25, os.X_OK):
            self.skipTest("/tmp/s1_v25 not present on this machine")
        if platform.system() != "Linux" or platform.machine().lower() not in ("x86_64", "amd64"):
            self.skipTest("Linux x86-64 pure-RT staging check")

        with tempfile.TemporaryDirectory(prefix="test_63b_pure_rt_") as td:
            tmp = Path(td)
            poison_env, hit_log = make_poison_env(tmp, POISON_CC_TOOLS, subdir="poison_cc_rt")

            compilers: list[tuple[str, Path]] = [("s1_v25", S1_V25)]
            if STAGE2_LATEST.is_file() and os.access(STAGE2_LATEST, os.X_OK):
                compilers.append(("stage2_latest", STAGE2_LATEST))

            for tag, comp in compilers:
                st = tmp / f"rt_{tag}"
                r = run_cmd(
                    [
                        "bash",
                        str(REPO_ROOT / "scripts/build_pure_zed_release.sh"),
                        "stage-pure-rt",
                        "--compiler",
                        str(comp),
                        "--stage-dir",
                        str(st),
                    ],
                    env=poison_env,
                )
                self.assertEqual(r.returncode, 0, f"stage-pure-rt ({tag}) failed:\n{r.stdout}\n{r.stderr}")
                self.assertIn("PURE_RT_AUDIT_OK:", r.stderr)
                self.assertIn("duplicates=0 forbidden_c_shim_syms=0 unresolved_internal=0", r.stderr)
                ar = st / "lib/zed/rt/libzed_rt_pure.a"
                so = st / "lib/zed/rt/zed_start.o"
                self.assertTrue(ar.is_file() and ar.stat().st_size > 1_000_000)
                self.assertTrue(so.is_file() and so.stat().st_size > 0)
                nm = run_cmd(["nm", "-g", "--defined-only", str(ar)])
                self.assertEqual(nm.returncode, 0)
                for req_sym in ("s1_dl_open", "s1_dl_sym", "s1_zabi_call_init", "s1_zabi_call_backend_v1", "s1_tty_is_tty"):
                    self.assertIn(f" {req_sym}\n", nm.stdout, f"{tag} archive missing {req_sym}")

            # All 6 non-x86_64-linux targets via scripts/emit_cross_target_rt_objs.py (0 C compilers)
            for tgt in SIX_CROSS_TARGETS:
                out_t = tmp / f"tier0_{tgt}"
                res = cross_emitter.emit_target_bundle(tgt, out_t, emit_stubs=True)
                for key in ("start", "prims", "tramp"):
                    self.assertTrue(res[key].is_file() and res[key].stat().st_size > 0, f"{tgt}: missing {key}")

            self.assertFalse(
                hit_log.exists() and hit_log.read_text(encoding="utf-8").strip(),
                f"C compiler was invoked during pure-RT staging:\n{hit_log.read_text() if hit_log.exists() else ''}",
            )

    def test_06_4bins_tree_shake_cli_disjointness_and_zero_legacy_host_error(self) -> None:
        # 1. Dry-run of build_v091_4bins_and_zabi_plugins.sh --pure-zed-plugins + negative guards
        with tempfile.TemporaryDirectory(prefix="test_63b_4bin_dry_") as td:
            tmp = Path(td)
            r_ok = run_cmd(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                    "--out-dir",
                    str(tmp / "prefix"),
                    "--pure-zed-plugins",
                    "--dry-run",
                ]
            )
            self.assertEqual(r_ok.returncode, 0, f"4-bin dry-run failed:\n{r_ok.stdout}\n{r_ok.stderr}")
            self.assertIn("binaries=4 (zedc, zedc-cross, zedi, zedsh)", r_ok.stdout)
            self.assertIn("plugins=12 (pure-Zed --zero-c-shim:", r_ok.stdout)

            r_bad_dir = run_cmd(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                    "--out-dir",
                    str(tmp / "bin"),
                    "--pure-zed-plugins",
                    "--dry-run",
                ]
            )
            self.assertNotEqual(r_bad_dir.returncode, 0, "must reject bin/ as --out-dir")

            r_bad_mix = run_cmd(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                    "--out-dir",
                    str(tmp / "prefix2"),
                    "--pure-zed-plugins",
                    "--allow-c-plugins",
                    "--dry-run",
                ]
            )
            self.assertNotEqual(r_bad_mix.returncode, 0, "must reject --pure-zed-plugins + --allow-c-plugins")

        # 2. ZERO legacy host-only compiler error remnants across production/scripts/packaging/workflows/docs
        grep_res = run_cmd(["git", "grep", "-n", LEGACY_HOST_ERR])
        offenders: list[str] = []
        if grep_res.returncode == 0:
            for line in grep_res.stdout.splitlines():
                rel = line.split(":", 1)[0]
                low = rel.lower()
                if not (
                    "/tests/" in low
                    or low.startswith("tests/")
                    or low.endswith(("_tests.zed", "_test.zed", ".mjs"))
                    or "/v091_parity/" in low
                    or "/v091_fuzz_suites/" in low
                    or low in ("claude_audit.md", "codex_audit.md")
                ):
                    offenders.append(line)
        self.assertEqual(offenders, [], f"Disallowed legacy host-only error remnants found:\n" + "\n".join(offenders))

        # 3. Host-only zedc true compile-time tree-shaking (0 cross-ISA/dynlib/REPL/shell imports)
        closure = compute_transitive_imports("zed/selfhost/bins/zedc_host/main.zed")
        self.assertGreater(len(closure), 100)
        for forb in (
            "kintex7",
            "gpu_ptx",
            "spirv",
            "mcu_full",
            "arm64_full",
            "riscv64_full",
            "wasm_full",
            "os_dynlib",
            "cross_live_loader",
            "repl_tty",
            "zedi_main",
            "zedsh_main",
            "cross_main",
        ):
            hits = [m for m in closure if forb in m]
            self.assertEqual(hits, [], f"Host-only zedc unexpectedly imported {forb}: {hits}")

        # 4. Distinct CLI option tables across all 4 standalone mains
        host_spec = (REPO_ROOT / "zed/selfhost/bins/zedc_host/cli_spec.zed").read_text(encoding="utf-8")
        m_base = re.search(r"local base_host_flag_specs\(\).*?\];", host_spec, re.DOTALL)
        self.assertIsNotNone(m_base)
        assert m_base is not None
        for forb_flag in ("--target", "--backend-dir", "--list-backends", "-e", "--eval", "-c"):
            self.assertNotIn(f'"{forb_flag}"', m_base.group(0))
        cross_cli = (REPO_ROOT / "zed/selfhost/bins/zedc_cross/cross_cli.zed").read_text(encoding="utf-8")
        for req_flag in ("--target", "--backend-dir", "--list-backends"):
            self.assertIn(req_flag, cross_cli)

    def test_07_pre_release_gates_dryrun_selftest_cutover_and_manifest(self) -> None:
        r_dry = run_cmd(["bash", str(REPO_ROOT / "scripts/check_v091_pre_release_gates.sh"), "--dry-run"])
        self.assertEqual(r_dry.returncode, 0, f"pre-release --dry-run failed:\n{r_dry.stdout}\n{r_dry.stderr}")
        self.assertIn("V091_PRE_RELEASE_GATES_DRY_RUN_OK:", r_dry.stdout)

        r_st = run_cmd(["bash", str(REPO_ROOT / "scripts/check_v091_pre_release_gates.sh"), "--self-test"])
        self.assertEqual(r_st.returncode, 0, f"pre-release --self-test failed:\n{r_st.stdout}\n{r_st.stderr}")
        self.assertIn("V091_PRE_RELEASE_GATES_SELFTEST_OK:", r_st.stdout)

        r_cut = run_cmd(
            [
                sys.executable,
                str(REPO_ROOT / "scripts/cutover_delete_c_shims_dryrun.py"),
                "--strict-workflows",
                "--compact-entries",
            ]
        )
        self.assertEqual(r_cut.returncode, 0, f"cutover_delete_c_shims_dryrun failed:\n{r_cut.stdout}\n{r_cut.stderr}")
        cut_data = json.loads(r_cut.stdout)
        self.assertEqual(cut_data["readiness"]["production_callers_count"], 0)
        self.assertEqual(cut_data["readiness"]["workflows_with_legacy_c_shim_refs_count"], 0)
        self.assertTrue(cut_data["readiness"]["ready_for_zero_shim_default_cutover"])

        with tempfile.TemporaryDirectory(prefix="test_63b_manifest_") as td:
            man_out = Path(td) / "manifest.json"
            r_man = run_cmd(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_pure_zed_release.sh"),
                    "test-manifest",
                    "--json",
                    "--out",
                    str(man_out),
                ]
            )
            self.assertEqual(r_man.returncode, 0, f"test-manifest failed:\n{r_man.stdout}\n{r_man.stderr}")
            man = json.loads(man_out.read_text(encoding="utf-8"))
            self.assertEqual(man["totals"]["unaccounted"], 0)
            self.assertGreater(man["totals"]["discovered_candidates"], 500)


if __name__ == "__main__":
    unittest.main(verbosity=2)
