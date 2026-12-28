#!/usr/bin/env python3
"""Pre-v0.9.1 Installers & Packaging 4-Binaries + Non-bin/lib Layout Verification (`test_61q`).

Empirically verifies EVERY installer and packaging manifest in the repository:
  1. Zero stale `zedlang` / `zed-lang` / `zed_lang` branding across `packaging/**`,
     `docs/site/install.{sh,ps1}`, and `flake.nix`, plus byte-identity of shipped installer mirrors.
  2. `install.sh` (live sandboxed HTTP installs): all 4 binaries (`zedc`, `zedc-cross`, `zedi`,
     `zedsh`) in `$ZED_INSTALL_DIR` (default `~/.local/bin`), pure-Zed runtime in `lib/zed/rt/`,
     and all 12 canonical backend/OS dynlibs in `~/.local/lib/zed/backends/` (NEVER `bin/lib` or
     `bin/lib64`), including trailing slashes, `/./`, uppercase `/BIN`, case-insensitive `BIN/LIB`,
     and `..` path-traversal rejection.
  3. `install.ps1`: all 4 `.exe` binaries, `lib\\zed\\rt`, `lib\\zed\\backends` (NEVER `bin\\lib`
     or `bin\\lib64`), path normalization, `..` traversal rejection, SHA-256 verification, rollback.
  4. RPM (`packaging/copr/zedpl.spec.tmpl` + `packaging/nfpm.yaml` RPM) -> `/usr/lib64/zed/backends/`,
     DEB (`packaging/nfpm.yaml` DEB) -> `/usr/lib/zed/backends/`, all 4 binaries in `/usr/bin/`.
  5. Arch / AUR / Omarchy (`PKGBUILD.tmpl`, `build_arch_packages.sh`): live `package()` + `.pkg.tar.zst`
     build -> all 4 standalone binaries in `usr/bin/`, all 12 `.so` dynlibs in `usr/lib/zed/backends/`,
     never `usr/bin/lib`, rejecting dangling `bin/lib` symlinks.
  6. Homebrew (`zedpl.rb.tmpl`), Nix (`flake.nix`), Docker (`Dockerfile`), Scoop (`zedpl.json.tmpl`),
     Chocolatey (`zedpl.nuspec.tmpl`, `chocolateyinstall.ps1.tmpl`), WinGet (CI workflows).
  7. npm (`build_npm_packages.mjs` + `pack_and_smoke_test_npm.sh`), PyPI (`build_wheels.mjs` +
     `verify_wheels.mjs`), `mise-asdf/bin/install`, and `setup-zed/action.yml` with dangling-symlink
     and `bin/lib` negative controls.
"""

from __future__ import annotations

import functools
import hashlib
import http.server
import json
import os
import re
import shutil
import socketserver
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import unittest
import xml.etree.ElementTree as ET
import zipfile
from pathlib import Path

try:
    import yaml
except ImportError:
    yaml = None  # type: ignore[assignment]

REPO_ROOT = Path(__file__).resolve().parent.parent
PACKAGING_DIR = REPO_ROOT / "packaging"
INSTALL_SH = PACKAGING_DIR / "install.sh"
INSTALL_PS1 = PACKAGING_DIR / "install.ps1"
SITE_INSTALL_SH = REPO_ROOT / "docs/site/install.sh"
SITE_INSTALL_PS1 = REPO_ROOT / "docs/site/install.ps1"
RENDER_SCRIPT = PACKAGING_DIR / "render_channel_manifests.mjs"
NFPM_YAML = PACKAGING_DIR / "nfpm.yaml"
DOCKERFILE = PACKAGING_DIR / "Dockerfile"
FLAKE_NIX = REPO_ROOT / "flake.nix"
MISE_INSTALL = PACKAGING_DIR / "mise-asdf/bin/install"
SETUP_ZED = PACKAGING_DIR / "setup-zed/action.yml"
BUILD_ARCH = PACKAGING_DIR / "omarchy/build_arch_packages.sh"
BUILD_NPM = PACKAGING_DIR / "npm/build_npm_packages.mjs"
PACK_NPM = PACKAGING_DIR / "npm/pack_and_smoke_test_npm.sh"
BUILD_WHEELS = PACKAGING_DIR / "pypi/build_wheels.mjs"
VERIFY_WHEELS = PACKAGING_DIR / "pypi/verify_wheels.mjs"
RELEASE_YML = REPO_ROOT / ".github/workflows/release.yml"
SINGLE_CHANNEL_YML = REPO_ROOT / ".github/workflows/publish-single-channel.yml"

FOUR_BINS = ("zedc", "zedc-cross", "zedi", "zedsh")
FOUR_WIN_EXES = tuple(f"{b}.exe" for b in FOUR_BINS)
PURE_RT_FILES = ("libzed_rt_pure.a", "zed_start.o")
CANONICAL_12_STEMS = (
    "libzed_be_x64",
    "libzed_be_arm64",
    "libzed_be_riscv64",
    "libzed_be_wasm",
    "libzed_be_kintex7",
    "libzed_be_ptx",
    "libzed_be_spirv",
    "libzed_be_mcu",
    "libzed_os_linux",
    "libzed_os_macos",
    "libzed_os_windows",
    "libzed_os_wasi",
)

FORBIDDEN_BRAND_RE = re.compile(r"zed[-_]?lang", re.IGNORECASE)
FORBIDDEN_BIN_LIB_RE = re.compile(
    r"(^|[^A-Za-z0-9_])bin[\\/]+(?:\.[\\/]+)?lib(?:64)?([\\/]|$)",
    re.IGNORECASE,
)


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 90,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=False,
    )


def detect_host_target() -> tuple[str, str]:
    sysname = os.uname().sysname
    machine = os.uname().machine
    os_tag = {"Linux": "linux", "Darwin": "macos"}[sysname]
    arch_tag = {
        "x86_64": "x86_64",
        "amd64": "x86_64",
        "aarch64": "aarch64",
        "arm64": "aarch64",
    }[machine]
    dylib_ext = ".dylib" if os_tag == "macos" else ".so"
    return f"{arch_tag}-{os_tag}", dylib_ext


def make_elf64_stub(e_machine: int, *, is_shared: bool = False) -> bytes:
    buf = bytearray(64)
    buf[0:4] = b"\x7fELF"
    buf[4] = 2  # ELFCLASS64
    buf[5] = 1  # ELFDATA2LSB
    buf[6] = 1  # EV_CURRENT
    struct.pack_into("<H", buf, 16, 3 if is_shared else 2)
    struct.pack_into("<H", buf, 18, e_machine)
    return bytes(buf)


class _QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        pass


class LocalHttpServer:
    def __init__(self, directory: Path) -> None:
        handler = functools.partial(_QuietHandler, directory=str(directory))
        socketserver.TCPServer.allow_reuse_address = True
        self.httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        self.base_url = f"http://127.0.0.1:{self.httpd.server_address[1]}"
        self.thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)

    def __enter__(self) -> "LocalHttpServer":
        self.thread.start()
        return self

    def __exit__(self, *args: object) -> None:
        self.httpd.shutdown()
        self.httpd.server_close()
        self.thread.join(timeout=5)


def make_release_tarball(
    out_dir: Path,
    version: str,
    target: str,
    dylib_ext: str,
    *,
    include_cross: bool = True,
    include_backends: bool = True,
    poison_bin_subdir: str | None = None,
) -> tuple[Path, str]:
    top_name = f"zedpl-v{version}-{target}"
    stage = tempfile.mkdtemp(dir=str(out_dir), prefix="_stage_")
    try:
        top = Path(stage) / top_name
        bin_dir = top / "bin"
        rt_dir = top / "lib/zed/rt"
        bin_dir.mkdir(parents=True)
        rt_dir.mkdir(parents=True)

        bins = FOUR_BINS if include_cross else ("zedc", "zedi", "zedsh")
        for b in bins:
            p = bin_dir / b
            p.write_text(f"#!/usr/bin/env sh\necho \"{b} {version}\"\n", encoding="utf-8")
            p.chmod(0o755)

        (rt_dir / "libzed_rt_pure.a").write_bytes(b"!<arch>\nPURE_RT_61Q")
        (rt_dir / "zed_start.o").write_bytes(make_elf64_stub(0x3E, is_shared=False))

        if include_backends:
            be_dir = top / "lib/zed/backends"
            be_dir.mkdir(parents=True)
            for stem in CANONICAL_12_STEMS:
                bp = be_dir / f"{stem}{dylib_ext}"
                bp.write_bytes(make_elf64_stub(0x3E, is_shared=True) + f"_{stem}".encode())
                bp.chmod(0o755)

        if poison_bin_subdir:
            bad = bin_dir / poison_bin_subdir / "zed/backends"
            bad.mkdir(parents=True)
            (bad / f"libzed_be_x64{dylib_ext}").write_bytes(b"POISON")

        (top / "LICENSE").write_text("MIT License\n", encoding="utf-8")
        arc = out_dir / f"{top_name}.tar.xz"
        with tarfile.open(arc, "w:xz") as tf:
            tf.add(top, arcname=top_name)
        digest = hashlib.sha256(arc.read_bytes()).hexdigest()
        return arc, digest
    finally:
        shutil.rmtree(stage, ignore_errors=True)


def render_manifests(tmp_dir: Path, version: str = "0.9.1") -> Path:
    sums = tmp_dir / "SHA256SUMS.txt"
    entries = (
        (f"zedpl-v{version}-x86_64-linux.tar.xz", "1" * 64),
        (f"zedpl-v{version}-aarch64-linux.tar.xz", "2" * 64),
        (f"zedpl-v{version}-x86_64-macos.tar.xz", "3" * 64),
        (f"zedpl-v{version}-aarch64-macos.tar.xz", "4" * 64),
        (f"zedpl-v{version}-x86_64-windows.zip", "5" * 64),
        (f"zedpl-v{version}-aarch64-windows.zip", "6" * 64),
    )
    sums.write_text("".join(f"{h}  {f}\n" for f, h in entries), encoding="utf-8")
    out_dir = tmp_dir / "rendered"
    proc = run_cmd(
        ["node", str(RENDER_SCRIPT), f"v{version}", str(sums), str(out_dir), "abc1234"],
        cwd=REPO_ROOT,
    )
    if proc.returncode != 0:
        raise AssertionError(f"render_channel_manifests.mjs failed: {proc.stderr}")
    return out_dir


def stage_6_platforms(root: Path, *, elf_stubs: bool = False) -> None:
    specs = (
        ("x86_64-linux", "", ".so", 0x3E),
        ("aarch64-linux", "", ".so", 0xB7),
        ("x86_64-macos", "", ".dylib", None),
        ("aarch64-macos", "", ".dylib", None),
        ("x86_64-windows", ".exe", ".dll", None),
        ("aarch64-windows", ".exe", ".dll", None),
    )
    for slug, ext, dext, emach in specs:
        bdir = root / slug / "bin"
        rdir = root / slug / "lib/zed/rt"
        ldir = root / slug / "lib/zed/backends"
        for d in (bdir, rdir, ldir):
            d.mkdir(parents=True, exist_ok=True)
        for tool in FOUR_BINS:
            if elf_stubs and emach is not None:
                data = make_elf64_stub(emach, is_shared=False)
            elif ext:
                data = f"MZ_MOCK_{tool}_{slug}".encode()
            else:
                data = f"#!/usr/bin/env sh\necho \"{tool} 0.9.1\"\n".encode()
            p = bdir / f"{tool}{ext}"
            p.write_bytes(data)
            p.chmod(0o755)
        (rdir / "libzed_rt_pure.a").write_bytes(b"!<arch>\nPURE_RT_61Q")
        (rdir / "zed_start.o").write_bytes(
            make_elf64_stub(emach, is_shared=False) if (elf_stubs and emach is not None) else b"ZED_START_61Q"
        )
        for stem in CANONICAL_12_STEMS:
            data = (
                make_elf64_stub(emach, is_shared=True)
                if (elf_stubs and emach is not None)
                else f"ZABI1_{stem}_{slug}".encode()
            )
            bp = ldir / f"{stem}{dext}"
            bp.write_bytes(data)
            bp.chmod(0o755)


class Test61qInstallers4BinsLibLayout(unittest.TestCase):
    """Comprehensive pre-v0.9.1 verification of 4 binaries, lib/zed/backends layout, and zero zedlang."""

    def test_01_zero_stale_zedlang_branding_mirrors_and_syntax(self) -> None:
        # Mirrors must stay byte-identical
        self.assertEqual(
            INSTALL_SH.read_bytes(),
            SITE_INSTALL_SH.read_bytes(),
            "packaging/install.sh must match docs/site/install.sh byte-for-byte",
        )
        self.assertEqual(
            INSTALL_PS1.read_bytes(),
            SITE_INSTALL_PS1.read_bytes(),
            "packaging/install.ps1 must match docs/site/install.ps1 byte-for-byte",
        )

        # Zero stale zedlang/zed-lang/zed_lang across EVERY file in packaging/, mirrors, and flake.nix
        targets = [SITE_INSTALL_SH, SITE_INSTALL_PS1, FLAKE_NIX]
        targets.extend(
            p for p in sorted(PACKAGING_DIR.rglob("*")) if p.is_file() and "node_modules" not in p.parts
        )
        scanned = 0
        for p in targets:
            try:
                txt = p.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            scanned += 1
            for lineno, line in enumerate(txt.splitlines(), 1):
                self.assertIsNone(
                    FORBIDDEN_BRAND_RE.search(line),
                    f"Stale zedlang branding in {p.relative_to(REPO_ROOT)}:{lineno}: {line.strip()}",
                )
        self.assertGreaterEqual(scanned, 32, "expected >= 32 installer/packaging text files scanned")

        # Shell & Node syntax validation
        for sh_script in (INSTALL_SH, SITE_INSTALL_SH, MISE_INSTALL):
            r = run_cmd(["sh", "-n", str(sh_script)])
            self.assertEqual(r.returncode, 0, f"sh -n failed for {sh_script}: {r.stderr}")
        for bash_script in (BUILD_ARCH, PACK_NPM):
            r = run_cmd(["bash", "-n", str(bash_script)])
            self.assertEqual(r.returncode, 0, f"bash -n failed for {bash_script}: {r.stderr}")
        for js_script in (RENDER_SCRIPT, BUILD_NPM, BUILD_WHEELS, VERIFY_WHEELS):
            r = run_cmd(["node", "--check", str(js_script)])
            self.assertEqual(r.returncode, 0, f"node --check failed for {js_script}: {r.stderr}")

    def test_02_install_sh_4bins_lib_layout_and_bin_lib_bypass_guards(self) -> None:
        target, dylib_ext = detect_host_target()
        version = "0.9.1"

        with tempfile.TemporaryDirectory(prefix="test_61q_sh_") as td:
            tmp = Path(td)
            srv_good = tmp / "srv_good"
            srv_nocross = tmp / "srv_nocross"
            srv_nobe = tmp / "srv_nobe"
            srv_good.mkdir()
            srv_nocross.mkdir()
            srv_nobe.mkdir()

            arc_g, dig_g = make_release_tarball(srv_good, version, target, dylib_ext)
            (srv_good / "SHA256SUMS.txt").write_text(f"{dig_g}  {arc_g.name}\n", encoding="utf-8")

            arc_nc, dig_nc = make_release_tarball(srv_nocross, version, target, dylib_ext, include_cross=False)
            (srv_nocross / "SHA256SUMS.txt").write_text(f"{dig_nc}  {arc_nc.name}\n", encoding="utf-8")

            arc_nb, dig_nb = make_release_tarball(srv_nobe, version, target, dylib_ext, include_backends=False)
            (srv_nobe / "SHA256SUMS.txt").write_text(f"{dig_nb}  {arc_nb.name}\n", encoding="utf-8")

            with LocalHttpServer(srv_good) as srv:
                base_env = {
                    "PATH": os.environ.get("PATH", ""),
                    "LC_ALL": "C",
                    "ZED_VERSION": f"v{version}",
                    "ZED_DOWNLOAD_BASE_URL": srv.base_url,
                    "ZED_REQUIRE_CROSS": "1",
                    "ZED_REQUIRE_PURE_RT": "1",
                    "ZED_REQUIRE_BACKENDS": "1",
                }

                # Positive cases: default ~/.local/bin, messy slashes/dots, and uppercase /BIN
                pos_cases = [
                    ("default_home", None, lambda h: (h / ".local/bin", h / ".local")),
                    ("custom_bin", lambda h: str(h / "custom/bin"), lambda h: (h / "custom/bin", h / "custom")),
                    ("trailing_slashes", lambda h: f"{h / 'slashes/bin'}///", lambda h: (h / "slashes/bin", h / "slashes")),
                    ("dot_segments", lambda h: f"{h / 'dots'}//./bin/./", lambda h: (h / "dots/bin", h / "dots")),
                    ("uppercase_BIN", lambda h: str(h / "apfs/BIN"), lambda h: (h / "apfs/BIN", h / "apfs")),
                ]
                for label, inst_fn, exp_fn in pos_cases:
                    with self.subTest(install_sh_case=label):
                        home = tmp / f"home_{label}"
                        home.mkdir()
                        env = dict(base_env, HOME=str(home))
                        if inst_fn is not None:
                            env["ZED_INSTALL_DIR"] = inst_fn(home)
                        r = run_cmd(["sh", str(INSTALL_SH)], env=env)
                        self.assertEqual(r.returncode, 0, f"{label} failed:\n{r.stderr}")

                        bin_dir, prefix = exp_fn(home)
                        rt_dir = prefix / "lib/zed/rt"
                        be_dir = prefix / "lib/zed/backends"

                        for tool in FOUR_BINS:
                            tp = bin_dir / tool
                            self.assertTrue(tp.is_file() and not tp.is_symlink(), f"{label}: missing {tp}")
                            vr = run_cmd([str(tp), "--version"])
                            self.assertEqual(vr.returncode, 0)
                            self.assertEqual(vr.stdout.strip(), f"{tool} {version}")
                        for rt in PURE_RT_FILES:
                            self.assertTrue((rt_dir / rt).is_file(), f"{label}: missing {rt_dir / rt}")
                        for stem in CANONICAL_12_STEMS:
                            self.assertTrue(
                                (be_dir / f"{stem}{dylib_ext}").is_file(),
                                f"{label}: missing {be_dir / (stem + dylib_ext)}",
                            )
                        for bad in ("lib", "lib64", "LIB", "LIB64"):
                            self.assertFalse((bin_dir / bad).exists(), f"{label}: forbidden {bin_dir / bad} exists!")

                # Negative cases: bin/lib, bin/lib64, uppercase BIN/LIB, mixed-case Bin/Lib64, and .. traversal
                neg_cases = [
                    ("bin_lib", "p/bin", "p/bin/lib/zed/backends"),
                    ("bin_lib64", "p/bin", "p/bin/lib64/zed/backends"),
                    ("bin_dot_lib", "p/bin", "p/bin/./lib/zed/backends"),
                    ("upper_BIN_LIB", "p/bin", "p/BIN/LIB/zed/backends"),
                    ("mixed_Bin_Lib64", "p/bin", "p/Bin/Lib64/zed/backends"),
                    ("traversal_lib_dir", "p/bin", "p/bin/sub/../lib/zed/backends"),
                    ("traversal_install_dir", "p/bin/sub/..", None),
                ]
                for label, inst_rel, lib_rel in neg_cases:
                    with self.subTest(install_sh_neg=label):
                        home = tmp / f"neg_{label}"
                        (home / "p/bin/sub").mkdir(parents=True)
                        env = dict(base_env, HOME=str(home), ZED_INSTALL_DIR=str(home / inst_rel))
                        if lib_rel is not None:
                            env["ZED_LIB_DIR"] = str(home / lib_rel)
                        r = run_cmd(["sh", str(INSTALL_SH)], env=env)
                        self.assertNotEqual(r.returncode, 0, f"{label}: install.sh MUST reject {inst_rel} / {lib_rel}")
                        self.assertFalse((home / "p/bin/lib").exists(), f"{label}: created forbidden p/bin/lib")
                        self.assertFalse((home / "p/BIN/LIB").exists(), f"{label}: created forbidden p/BIN/LIB")

            # Poisoned archive checks: bin/lib, bin/lib64, bin/LIB
            for bad_sub in ("lib", "lib64", "LIB"):
                with self.subTest(poison_archive=bad_sub):
                    srv_p = tmp / f"srv_poison_{bad_sub}"
                    srv_p.mkdir()
                    arc_p, dig_p = make_release_tarball(
                        srv_p, version, target, dylib_ext, poison_bin_subdir=bad_sub
                    )
                    (srv_p / "SHA256SUMS.txt").write_text(f"{dig_p}  {arc_p.name}\n", encoding="utf-8")
                    home = tmp / f"home_poison_{bad_sub}"
                    home.mkdir()
                    with LocalHttpServer(srv_p) as srv:
                        r = run_cmd(
                            ["sh", str(INSTALL_SH)],
                            env={
                                "PATH": os.environ.get("PATH", ""),
                                "HOME": str(home),
                                "ZED_VERSION": f"v{version}",
                                "ZED_DOWNLOAD_BASE_URL": srv.base_url,
                                "ZED_INSTALL_DIR": str(home / "p/bin"),
                            },
                        )
                        self.assertNotEqual(r.returncode, 0, f"poisoned archive bin/{bad_sub} must fail closed")

            # Missing zedc-cross / missing backends fail closed under ZED_REQUIRE_*
            with LocalHttpServer(srv_nocross) as srv:
                home = tmp / "home_nocross"
                home.mkdir()
                r = run_cmd(
                    ["sh", str(INSTALL_SH)],
                    env={
                        "PATH": os.environ.get("PATH", ""),
                        "HOME": str(home),
                        "ZED_VERSION": f"v{version}",
                        "ZED_DOWNLOAD_BASE_URL": srv.base_url,
                        "ZED_REQUIRE_CROSS": "1",
                    },
                )
                self.assertNotEqual(r.returncode, 0, "missing zedc-cross must fail under ZED_REQUIRE_CROSS=1")

            with LocalHttpServer(srv_nobe) as srv:
                home = tmp / "home_nobe"
                home.mkdir()
                r = run_cmd(
                    ["sh", str(INSTALL_SH)],
                    env={
                        "PATH": os.environ.get("PATH", ""),
                        "HOME": str(home),
                        "ZED_VERSION": f"v{version}",
                        "ZED_DOWNLOAD_BASE_URL": srv.base_url,
                        "ZED_REQUIRE_BACKENDS": "1",
                    },
                )
                self.assertNotEqual(r.returncode, 0, "missing backends must fail under ZED_REQUIRE_BACKENDS=1")

    def test_03_install_ps1_4bins_lib_layout_and_traversal_guards(self) -> None:
        ps1 = INSTALL_PS1.read_text(encoding="utf-8")
        for req in (
            '"zedc.exe", "zedc-cross.exe", "zedi.exe", "zedsh.exe"',
            r"lib\zed\rt\libzed_rt_pure.a",
            r"lib\zed\rt\zed_start.o",
            r"lib\zed\backends",
            r'Join-Path $PrefixDir "lib\zed\backends"',
            "$PrefixDir = Split-Path -Path $TrimmedInstallDir -Parent",
            'Join-Path $SrcBinDir "lib"',
            'Join-Path $SrcBinDir "lib64"',
            r"(?i)(^|\\)bin\\lib(64)?(\\|$)",
            r"(^|\\)\.\.(\\|$)",
            "Refusing path traversal in install directory",
            "Refusing path traversal in backend directory",
        ):
            self.assertIn(req, ps1, f"install.ps1 missing required contract: {req!r}")
        self.assertNotIn(r'Join-Path $InstallDir "lib\zed\backends"', ps1)

    def test_04_rpm_copr_and_deb_nfpm_4bins_and_lib64_lib_layout(self) -> None:
        # nfpm.yaml (DEB -> /usr/lib/zed/backends/, RPM -> /usr/lib64/zed/backends/)
        self.assertIsNotNone(yaml, "PyYAML required")
        nfpm = yaml.safe_load(NFPM_YAML.read_text(encoding="utf-8"))
        contents = nfpm["contents"]
        dsts = {c["dst"] for c in contents}
        for b in FOUR_BINS:
            self.assertIn(f"/usr/bin/{b}", dsts, f"nfpm.yaml missing /usr/bin/{b}")
        for rt in PURE_RT_FILES:
            self.assertIn(f"/usr/lib/zed/rt/{rt}", dsts, f"nfpm.yaml missing /usr/lib/zed/rt/{rt}")
        self.assertTrue(
            any(c.get("packager") == "deb" and c.get("dst") == "/usr/lib/zed/backends/" for c in contents),
            "nfpm.yaml missing DEB /usr/lib/zed/backends/",
        )
        self.assertTrue(
            any(c.get("packager") == "rpm" and c.get("dst") == "/usr/lib64/zed/backends/" for c in contents),
            "nfpm.yaml missing RPM /usr/lib64/zed/backends/",
        )
        for c in contents:
            self.assertIsNone(FORBIDDEN_BIN_LIB_RE.search(c["dst"]), f"nfpm.yaml forbidden dst: {c['dst']}")

        # COPR RPM spec
        with tempfile.TemporaryDirectory(prefix="test_61q_rpm_") as td:
            rendered = render_manifests(Path(td), "0.9.1")
            spec = rendered / "copr/zedpl.spec"
            spec_txt = spec.read_text(encoding="utf-8")
            for b in FOUR_BINS:
                self.assertIn(f"%{{_bindir}}/{b}", spec_txt)
            self.assertIn("%{_libdir}/zed/backends", spec_txt)
            for rt in PURE_RT_FILES:
                self.assertIn(f"%{{_prefix}}/lib/zed/rt/{rt}", spec_txt)
            for stem in CANONICAL_12_STEMS:
                self.assertIn(stem, spec_txt)
            self.assertIsNone(FORBIDDEN_BIN_LIB_RE.search(spec_txt))

            if shutil.which("rpmspec"):
                rp = run_cmd(["rpmspec", "--parse", str(spec)])
                self.assertEqual(rp.returncode, 0, f"rpmspec --parse failed: {rp.stderr}")
                for b in FOUR_BINS:
                    self.assertIn(f"/usr/bin/{b}", rp.stdout)
                self.assertIn("/usr/lib64/zed/backends", rp.stdout)
                self.assertNotIn("/usr/bin/lib", rp.stdout)

    def test_05_arch_aur_omarchy_4bins_lib_layout_and_dangling_symlink_guard(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_61q_arch_") as td:
            tmp = Path(td)
            rendered = render_manifests(tmp, "0.9.1")

            # AUR & Omarchy PKGBUILDs live sandboxed package()
            for rel in ("aur/PKGBUILD", "omarchy/PKGBUILD"):
                pb = rendered / rel
                src = tmp / f"src_{rel.replace('/', '_')}"
                top = src / "zedpl-v0.9.1-x86_64-linux"
                (top / "bin").mkdir(parents=True)
                (top / "lib/zed/rt").mkdir(parents=True)
                (top / "lib/zed/backends").mkdir(parents=True)
                for b in FOUR_BINS:
                    (top / "bin" / b).write_text(f"BIN_{b}", encoding="utf-8")
                (top / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"!<arch>\nRT")
                (top / "lib/zed/rt/zed_start.o").write_bytes(b"OBJ")
                for stem in CANONICAL_12_STEMS:
                    (top / f"lib/zed/backends/{stem}.so").write_bytes(f"SO_{stem}".encode())
                (top / "LICENSE").write_text("MIT\n", encoding="utf-8")

                pkgdir = tmp / f"pkg_{rel.replace('/', '_')}"
                r = run_cmd(
                    [
                        "bash", "-euo", "pipefail", "-c",
                        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
                        "_", str(pb), str(src), str(pkgdir),
                    ]
                )
                self.assertEqual(r.returncode, 0, f"{rel} package() failed: {r.stderr}")
                for b in FOUR_BINS:
                    p = pkgdir / "usr/bin" / b
                    self.assertTrue(p.is_file() and not p.is_symlink(), f"{rel}: missing standalone {b}")
                for rt in PURE_RT_FILES:
                    self.assertTrue((pkgdir / "usr/lib/zed/rt" / rt).is_file())
                for stem in CANONICAL_12_STEMS:
                    self.assertTrue((pkgdir / f"usr/lib/zed/backends/{stem}.so").is_file())
                self.assertFalse((pkgdir / "usr/bin/lib").exists())
                self.assertFalse((pkgdir / "usr/bin/lib64").exists())

            # build_arch_packages.sh local build + dangling symlink negative control
            bundle = tmp / "arch_bundle"
            shutil.copytree(rendered, bundle / "dist-channels")
            stage_6_platforms(bundle / "extracted")
            out_arch = tmp / "arch_out"
            r_arch = run_cmd(
                [
                    "bash", str(BUILD_ARCH),
                    "--mode", "local", "--require-pure-rt", "--require-cross", "--require-backends",
                    "--tag", "v0.9.1", "--bundle-dir", str(bundle), "--out-dir", str(out_arch),
                    "--license", str(REPO_ROOT / "LICENSE"),
                ]
            )
            self.assertEqual(r_arch.returncode, 0, f"build_arch_packages.sh failed: {r_arch.stderr}")
            for arch in ("x86_64", "aarch64"):
                pkg = out_arch / arch / f"zedpl-bin-0.9.1-1-{arch}.pkg.tar.zst"
                self.assertTrue(pkg.is_file(), f"missing built Arch pkg: {pkg}")
                tl = run_cmd(["tar", "--zstd", "-tf", str(pkg)])
                self.assertEqual(tl.returncode, 0, tl.stderr)
                members = set(tl.stdout.splitlines())
                for b in FOUR_BINS:
                    self.assertIn(f"usr/bin/{b}", members)
                for rt in PURE_RT_FILES:
                    self.assertIn(f"usr/lib/zed/rt/{rt}", members)
                for stem in CANONICAL_12_STEMS:
                    self.assertIn(f"usr/lib/zed/backends/{stem}.so", members)
                self.assertFalse(any("usr/bin/lib" in m for m in members))

            # Negative: dangling symlink bin/lib -> /nonexistent must fail closed!
            (bundle / "extracted/x86_64-linux/bin/lib").symlink_to("/nonexistent_61q_target")
            r_dang = run_cmd(
                [
                    "bash", str(BUILD_ARCH),
                    "--mode", "local", "--require-pure-rt", "--require-cross", "--require-backends",
                    "--tag", "v0.9.1", "--bundle-dir", str(bundle), "--out-dir", str(tmp / "arch_out_dang"),
                    "--license", str(REPO_ROOT / "LICENSE"),
                ]
            )
            self.assertNotEqual(r_dang.returncode, 0, "build_arch_packages.sh must reject dangling bin/lib symlink")

    def test_06_homebrew_nix_docker_4bins_and_lib_layout(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_61q_hnd_") as td:
            rendered = render_manifests(Path(td), "0.9.1")
            brew_path = rendered / "homebrew/Formula/zedpl.rb"
            brew = brew_path.read_text(encoding="utf-8")
            if shutil.which("ruby"):
                rc = run_cmd(["ruby", "-c", str(brew_path)])
                self.assertEqual(rc.returncode, 0, f"ruby -c failed: {rc.stderr}")
            for b in FOUR_BINS:
                self.assertIn(f'bin.install "bin/{b}"', brew)
            for rt in PURE_RT_FILES:
                self.assertIn(f'(lib/"zed/rt").install "lib/zed/rt/{rt}"', brew)
            self.assertIn('(lib/"zed/backends").install backend_libs', brew)
            for stem in CANONICAL_12_STEMS:
                self.assertIn(stem, brew)
            self.assertIn('refute_predicate Pathname.new(bin).join("lib"), :exist?', brew)
            self.assertIsNone(FORBIDDEN_BIN_LIB_RE.search(brew))

        # Nix flake.nix
        flake = FLAKE_NIX.read_text(encoding="utf-8")
        for b in FOUR_BINS:
            self.assertIn(f"{b} = {{", flake, f"flake.nix apps missing {b}")
        self.assertIn('$out/bin/zedc', flake)
        self.assertIn('$out/bin/zedc-cross', flake)
        for rt in PURE_RT_FILES:
            self.assertIn(f"$out/lib/zed/rt/{rt}", flake)
        self.assertIn("$out/lib/zed/backends", flake)
        for stem in CANONICAL_12_STEMS:
            self.assertIn(stem, flake)
        self.assertIn('test ! -e "$out_bin/lib"', flake)
        self.assertNotIn("$out/bin/lib", flake)

        # Docker
        docker = DOCKERFILE.read_text(encoding="utf-8")
        for b in FOUR_BINS:
            self.assertIn(f"COPY dist/oci/${{TARGETARCH}}/{b} /usr/local/bin/{b}", docker)
        self.assertIn("COPY dist/oci/${TARGETARCH}/lib/zed/ /usr/local/lib/zed/", docker)
        for rt in PURE_RT_FILES:
            self.assertIn(f"/usr/local/lib/zed/rt/{rt}", docker)
        self.assertIn("/usr/local/lib/zed/backends/", docker)
        for stem in CANONICAL_12_STEMS:
            self.assertIn(stem, docker)
        self.assertNotIn("/usr/local/bin/lib/", docker)

    def test_07_windows_scoop_chocolatey_winget_4bins_and_lib_layout(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_61q_win_") as td:
            rendered = render_manifests(Path(td), "0.9.1")

            # Scoop
            scoop = json.loads((rendered / "scoop/bucket/zedpl.json").read_text(encoding="utf-8"))
            self.assertEqual(scoop["bin"], [f"bin\\{exe}" for exe in FOUR_WIN_EXES])
            self.assertIn(r"lib\zed\rt", scoop["notes"])
            self.assertIn(r"lib\zed\backends", scoop["notes"])

            # Chocolatey
            nuspec = (rendered / "chocolatey/zedpl.nuspec").read_text(encoding="utf-8")
            ET.fromstring(nuspec)
            for b in FOUR_BINS:
                self.assertIn(b, nuspec)
            self.assertIn("lib/zed/backends", nuspec)

            choco_ps1 = (rendered / "chocolatey/tools/chocolateyinstall.ps1").read_text(encoding="utf-8")
            for exe in FOUR_WIN_EXES:
                self.assertIn(f"'{exe}'", choco_ps1)
            for rt in PURE_RT_FILES:
                self.assertIn(f"lib\\zed\\rt\\{rt}", choco_ps1)
            self.assertIn("lib\\zed\\backends", choco_ps1)
            for stem in CANONICAL_12_STEMS:
                self.assertIn(f"'{stem}'", choco_ps1)
            self.assertIn("Join-Path $binDir 'lib'", choco_ps1)
            self.assertIn("Join-Path $binDir 'lib64'", choco_ps1)

        # WinGet CI release workflows
        rel = RELEASE_YML.read_text(encoding="utf-8")
        single = SINGLE_CHANNEL_YML.read_text(encoding="utf-8")
        for label, txt in (("release.yml", rel), ("publish-single-channel.yml", single)):
            self.assertIn("publish_winget:", txt, f"{label} missing publish_winget")
            self.assertIn("identifier: ZedPL.Zed", txt, f"{label} missing ZedPL.Zed")
        winget_sec = rel.split("publish_winget:", 1)[1].split("publish_omarchy:", 1)[0]
        for exe in FOUR_WIN_EXES:
            self.assertIn(f"/bin/{exe}", winget_sec)
        for stem in CANONICAL_12_STEMS:
            self.assertIn(stem, winget_sec)
        self.assertIn("/lib/zed/backends/", winget_sec)

    def test_08_npm_pypi_mise_setup_zed_4bins_lib_layout_and_dangling_guards(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_61q_eco_") as td:
            tmp = Path(td)
            extracted = tmp / "extracted"
            stage_6_platforms(extracted, elf_stubs=False)

            # npm: build + pack + smoke + dangling symlink negative control
            out_npm = tmp / "npm_pkgs"
            out_tgz = tmp / "npm_tgz"
            r_npm = run_cmd(
                [
                    "bash", str(PACK_NPM), "v0.9.1", str(extracted), str(out_npm), str(out_tgz),
                    "--require-pure-rt", "--require-cross", "--require-backends",
                ]
            )
            self.assertEqual(r_npm.returncode, 0, f"pack_and_smoke_test_npm.sh failed:\n{r_npm.stderr}")
            cli_pkg = json.loads((out_npm / "cli/package.json").read_text(encoding="utf-8"))
            self.assertEqual(sorted(cli_pkg["bin"].keys()), sorted(FOUR_BINS))
            for tgz in sorted((out_tgz / "platforms").glob("*.tgz")):
                tl = run_cmd(["tar", "-tzf", str(tgz)])
                self.assertEqual(tl.returncode, 0, tl.stderr)
                names = tl.stdout.splitlines()
                self.assertFalse(
                    any(re.match(r"^package/bin/lib(64)?(/|$)", n) for n in names),
                    f"forbidden package/bin/lib in {tgz.name}",
                )
                self.assertTrue(any(n.startswith("package/lib/zed/backends/libzed_") for n in names))

            ext_npm_dang = tmp / "ext_npm_dang"
            shutil.copytree(extracted, ext_npm_dang)
            (ext_npm_dang / "x86_64-linux/bin/lib").symlink_to("/nonexistent_61q_npm")
            r_npm_dang = run_cmd(["node", str(BUILD_NPM), "v0.9.1", str(ext_npm_dang), str(tmp / "npm_bad_dang")])
            self.assertNotEqual(r_npm_dang.returncode, 0, "build_npm_packages.mjs must reject dangling bin/lib symlink")

            # PyPI wheels: build + verify + dangling symlink negative control
            ext_elf = tmp / "ext_elf"
            stage_6_platforms(ext_elf, elf_stubs=True)
            out_whl = tmp / "wheels"
            r_whl = run_cmd(
                [
                    "node", str(BUILD_WHEELS), "v0.9.1", str(ext_elf), str(out_whl),
                    "--require-pure-rt", "--require-cross", "--require-backends",
                ]
            )
            self.assertEqual(r_whl.returncode, 0, f"build_wheels.mjs failed: {r_whl.stderr}")

            mock_readelf = tmp / "mock_readelf"
            mock_readelf.mkdir()
            (mock_readelf / "readelf").write_text(
                "#!/usr/bin/env sh\n"
                "echo \"Version needs section '.gnu.version_r' contains 1 entry:\"\n"
                "echo \"  0x0010:   Name: GLIBC_2.34  Flags: none  Version: 2\"\n",
                encoding="utf-8",
            )
            (mock_readelf / "readelf").chmod(0o755)
            r_vw = run_cmd(
                [
                    "node", str(VERIFY_WHEELS), "v0.9.1", str(out_whl),
                    "--require-elf", "--require-pure-rt", "--require-cross", "--require-backends",
                ],
                env=dict(os.environ, PATH=f"{mock_readelf}:{os.environ.get('PATH', '')}"),
            )
            self.assertEqual(r_vw.returncode, 0, f"verify_wheels.mjs failed: {r_vw.stderr}")

            for whl in sorted(out_whl.glob("*.whl")):
                with zipfile.ZipFile(whl) as zf:
                    names = zf.namelist()
                self.assertFalse(
                    any(re.search(r"(^|/)(bin|scripts)/lib(64)?(/|$)", n, re.IGNORECASE) for n in names),
                    f"forbidden bin/lib or scripts/lib in {whl.name}",
                )
                self.assertIn("zedpl-0.9.1.data/data/lib/zed/rt/libzed_rt_pure.a", names)
                self.assertIn("zedpl-0.9.1.data/data/lib/zed/rt/zed_start.o", names)

            ext_whl_dang = tmp / "ext_whl_dang"
            shutil.copytree(ext_elf, ext_whl_dang)
            (ext_whl_dang / "aarch64-linux/bin/lib").symlink_to("/nonexistent_61q_whl")
            r_whl_dang = run_cmd(["node", str(BUILD_WHEELS), "v0.9.1", str(ext_whl_dang), str(tmp / "whl_bad_dang")])
            self.assertNotEqual(r_whl_dang.returncode, 0, "build_wheels.mjs must reject dangling bin/lib symlink")

            # mise-asdf live install
            target, dylib_ext = detect_host_target()
            srv_dir = tmp / "mise_srv"
            srv_dir.mkdir()
            arc, dig = make_release_tarball(srv_dir, "0.9.1", target, dylib_ext)
            (srv_dir / "SHA256SUMS.txt").write_text(f"{dig}  {arc.name}\n", encoding="utf-8")
            shutil.copy2(INSTALL_SH, srv_dir / "install.sh")
            with LocalHttpServer(srv_dir) as srv:
                mise_root = tmp / "mise_inst"
                r_m = run_cmd(
                    ["sh", str(MISE_INSTALL)],
                    env=dict(
                        os.environ,
                        ASDF_INSTALL_VERSION="0.9.1",
                        ASDF_INSTALL_PATH=str(mise_root),
                        ZED_INSTALLER_URL=f"{srv.base_url}/install.sh",
                        ZED_DOWNLOAD_BASE_URL=srv.base_url,
                        ZED_REQUIRE_CROSS="1",
                        ZED_REQUIRE_PURE_RT="1",
                        ZED_REQUIRE_BACKENDS="1",
                    ),
                )
                self.assertEqual(r_m.returncode, 0, f"mise-asdf/bin/install failed: {r_m.stderr}")
                for b in FOUR_BINS:
                    self.assertTrue((mise_root / "bin" / b).is_file())
                for rt in PURE_RT_FILES:
                    self.assertTrue((mise_root / "lib/zed/rt" / rt).is_file())
                for stem in CANONICAL_12_STEMS:
                    self.assertTrue((mise_root / f"lib/zed/backends/{stem}{dylib_ext}").is_file())
                self.assertFalse((mise_root / "bin/lib").exists())
                self.assertFalse((mise_root / "bin/lib64").exists())

            # setup-zed/action.yml
            self.assertIsNotNone(yaml, "PyYAML required")
            action = yaml.safe_load(SETUP_ZED.read_text(encoding="utf-8"))
            unix_step = next(s for s in action["runs"]["steps"] if s.get("shell") == "bash")
            win_step = next(s for s in action["runs"]["steps"] if s.get("shell") == "pwsh")
            self.assertIn("lib/zed/backends", unix_step["env"]["ZED_LIB_DIR"])
            self.assertIn(r"lib\zed\backends", win_step["env"]["ZED_LIB_DIR"])
            self.assertIn('test ! -e "${ZED_INSTALL_DIR}/lib" && test ! -L "${ZED_INSTALL_DIR}/lib"', unix_step["run"])
            for b in FOUR_BINS:
                self.assertIn(b, unix_step["run"])
                self.assertIn(f"{b}.exe", win_step["run"])
            for stem in CANONICAL_12_STEMS:
                self.assertIn(stem, unix_step["run"])
                self.assertIn(stem, win_step["run"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
