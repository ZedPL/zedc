#!/usr/bin/env python3
"""Pre-v0.9.1 16-Channel Installers, Non-bin/lib Dynlib Paths & macOS JIT Audit Suite (`agy60v`).

Empirically verifies every packaging directive across all 16 distribution channels:
  1. Every platform release ships 4 standalone binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) —
     never symlinks or aliases.
  2. Orthogonal dynlibs (`libzed_be_*`, `libzed_os_*`, all 12 canonical stems) NEVER land in
     `bin/lib` or `bin/lib64`; every channel places them in its proper sibling/system libdir:
       - `install.sh` (`~/.local/bin`): `$(dirname "$ZED_INSTALL_DIR")/lib/zed/backends/`
       - RPM (COPR `zedpl.spec` + `nfpm.yaml`): `/usr/lib64/zed/backends/` (`%{_libdir}/zed/backends/`)
       - DEB (`nfpm.yaml`): `/usr/lib/zed/backends/`
       - Homebrew (`zedpl.rb`): `#{lib}/zed/backends/`
       - Arch/AUR/Omarchy: `/usr/lib/zed/backends/`
       - Nix (`flake.nix`): `$out/lib/zed/backends/`
       - Docker (`Dockerfile`): `/usr/local/lib/zed/backends/`
       - Windows (`install.ps1`, Scoop, Chocolatey, WinGet): `<prefix>\\lib\\zed\\backends\\`
       - npm (`@zedpl/cli-*`), PyPI wheels (`data/lib/zed/backends`), `mise`/`asdf`, `setup-zed`, WASM
     AND `zedc-cross` discovers every single channel's installed dynlib path without ever probing `bin/lib`.
  3. macOS Hardened Runtime JIT without `xcode-tools`: verifies `packaging/macos/entitlements.plist`
     and live zero-xcode ad-hoc Mach-O 64 `LC_CODE_SIGNATURE` + `com.apple.security.cs.allow-jit`
     signing, idempotent re-signing, and tamper rejection on BOTH ARM64 and x86_64 Mach-O binaries
     with poison `codesign`/`xcrun`/`xcode-select`/`xcodebuild`/`clang` shims on `PATH`.
  4. Zero stale legacy branding across `packaging/**`, `packaging/install.sh`, `packaging/install.ps1`
     (plus byte-identity with `docs/site/install.{sh,ps1}`), and fail-closed branding/bin-lib guards
     in `packaging/render_channel_manifests.mjs`.
"""

from __future__ import annotations

import functools
import hashlib
import http.server
import json
import os
import plistlib
import re
import shutil
import socketserver
import stat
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

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
PACKAGING_DIR = REPO_ROOT / "packaging"
INSTALL_SH = PACKAGING_DIR / "install.sh"
INSTALL_PS1 = PACKAGING_DIR / "install.ps1"
SITE_INSTALL_SH = REPO_ROOT / "docs/site/install.sh"
SITE_INSTALL_PS1 = REPO_ROOT / "docs/site/install.ps1"
ENTITLEMENTS_PLIST = PACKAGING_DIR / "macos/entitlements.plist"
RENDER_SCRIPT = PACKAGING_DIR / "render_channel_manifests.mjs"
BUILD_ARCH_SCRIPT = PACKAGING_DIR / "omarchy/build_arch_packages.sh"
BUILD_NPM_SCRIPT = PACKAGING_DIR / "npm/build_npm_packages.mjs"
PACK_NPM_SCRIPT = PACKAGING_DIR / "npm/pack_and_smoke_test_npm.sh"
BUILD_WHEELS_SCRIPT = PACKAGING_DIR / "pypi/build_wheels.mjs"
VERIFY_WHEELS_SCRIPT = PACKAGING_DIR / "pypi/verify_wheels.mjs"
MISE_INSTALL_SCRIPT = PACKAGING_DIR / "mise-asdf/bin/install"
SETUP_ZED_ACTION = PACKAGING_DIR / "setup-zed/action.yml"
NFPM_YAML = PACKAGING_DIR / "nfpm.yaml"
DOCKERFILE = PACKAGING_DIR / "Dockerfile"
FLAKE_NIX = REPO_ROOT / "flake.nix"
RELEASE_YML = REPO_ROOT / ".github/workflows/release.yml"
SINGLE_CHANNEL_YML = REPO_ROOT / ".github/workflows/publish-single-channel.yml"
BUILD_4BINS_SCRIPT = REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"
BUILD_RELEASE_SCRIPT = REPO_ROOT / "scripts/build_pure_zed_release.sh"

FOUR_BINS = ("zedc", "zedc-cross", "zedi", "zedsh")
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

REQUIRED_MACOS_ENTITLEMENTS = (
    "com.apple.security.cs.allow-jit",
    "com.apple.security.cs.allow-unsigned-executable-memory",
    "com.apple.security.cs.disable-library-validation",
)

FORBIDDEN_BRAND_RE = re.compile("zed" + "lang", re.IGNORECASE)
FORBIDDEN_XCODE_TOOLS_RE = re.compile(
    r"\b(?:codesign|codesign_allocate|xcode-select|xcodebuild|xcrun|clang|install_name_tool)\b"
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


def build_minimal_macho64(
    path: Path,
    *,
    cputype: int = 0x0100000C,  # CPU_TYPE_ARM64
    cpusubtype: int = 0,
    text_pages: int = 3,
) -> None:
    """Build a valid 64-bit little-endian Mach-O executable with __TEXT and __LINKEDIT."""
    page_size = 4096
    text_sect_off = page_size
    text_filesize = page_size * text_pages
    le_fileoff = text_filesize
    le_filesize = 64

    buf = bytearray(le_fileoff + le_filesize)
    sizeofcmds = (72 + 80) + 72
    struct.pack_into("<IIIIIIII", buf, 0, 0xFEEDFACF, cputype, cpusubtype, 2, 2, sizeofcmds, 0, 0)

    # LC_SEGMENT_64 __TEXT
    off = 32
    struct.pack_into("<II", buf, off, 0x19, 152)
    buf[off + 8 : off + 14] = b"__TEXT"
    struct.pack_into("<QQQQIIII", buf, off + 24, 0x100000000, text_filesize, 0, text_filesize, 5, 5, 1, 0)

    # section_64 __text
    soff = off + 72
    buf[soff : soff + 6] = b"__text"
    buf[soff + 16 : soff + 22] = b"__TEXT"
    struct.pack_into("<QQIIIIIIII", buf, soff + 32, 0x100001000, 32, text_sect_off, 2, 0, 0, 0, 0, 0, 0)
    if cputype == 0x0100000C:
        buf[text_sect_off : text_sect_off + 4] = b"\xc0\x03\x5f\xd6"  # ARM64 ret
    else:
        buf[text_sect_off : text_sect_off + 4] = b"\x31\xc0\xc3\x90"  # x86_64 xor eax,eax; ret; nop
    # Populate a second code page to exercise multi-page SHA-256 code-slot hashing.
    if text_pages >= 2:
        buf[page_size + 256 : page_size + 272] = b"ZEDPL_MACHO_JIT!"

    # LC_SEGMENT_64 __LINKEDIT
    off += 152
    struct.pack_into("<II", buf, off, 0x19, 72)
    buf[off + 8 : off + 18] = b"__LINKEDIT"
    struct.pack_into("<QQQQIIII", buf, off + 24, 0x100000000 + text_filesize, 16384, le_fileoff, le_filesize, 1, 1, 0, 0)

    path.write_bytes(buf)
    path.chmod(0o755)


def verify_macho64_hardened_jit_signature(path: Path) -> tuple[bool, list[str]]:
    """Strict structural + cryptographic verifier for LC_CODE_SIGNATURE + Hardened Runtime JIT entitlements."""
    errors: list[str] = []
    raw = path.read_bytes()
    if len(raw) < 32 or struct.unpack_from("<I", raw, 0)[0] != 0xFEEDFACF:
        return False, ["not a 64-bit little-endian Mach-O binary"]

    ncmds, sizeofcmds = struct.unpack_from("<II", raw, 16)
    end_cmds = 32 + sizeofcmds
    if end_cmds > len(raw):
        return False, ["load commands exceed file length"]

    cs_off = cs_size = None
    le_fileoff = le_filesize = le_vmsize = None
    off = 32
    for _ in range(ncmds):
        if off + 8 > end_cmds:
            break
        cmd, csz = struct.unpack_from("<II", raw, off)
        if csz < 8 or off + csz > end_cmds:
            errors.append(f"invalid load command size {csz} at offset {off}")
            break
        if cmd == 0x1D and csz >= 16:
            cs_off, cs_size = struct.unpack_from("<II", raw, off + 8)
        elif cmd == 0x19 and csz >= 72:
            segname = raw[off + 8 : off + 24].split(b"\x00", 1)[0]
            if segname == b"__LINKEDIT":
                le_vmsize = struct.unpack_from("<Q", raw, off + 32)[0]
                le_fileoff, le_filesize = struct.unpack_from("<QQ", raw, off + 40)
        off += csz

    if cs_off is None or cs_size is None or cs_off <= 0 or cs_off + cs_size > len(raw):
        return False, ["missing or out-of-bounds LC_CODE_SIGNATURE"]
    if cs_off % 16 != 0:
        errors.append(f"LC_CODE_SIGNATURE dataoff {cs_off} is not 16-byte aligned")
    if le_fileoff is None or le_filesize is None or le_vmsize is None:
        errors.append("missing __LINKEDIT segment")
    else:
        if le_fileoff + le_filesize < cs_off + cs_size:
            errors.append("__LINKEDIT filesize does not cover LC_CODE_SIGNATURE")
        if le_vmsize % 16384 != 0 or le_vmsize < le_filesize:
            errors.append(f"__LINKEDIT vmsize {le_vmsize} must be 16 KiB aligned and >= filesize {le_filesize}")

    sb = raw[cs_off : cs_off + cs_size]
    if len(sb) < 28:
        return False, ["CS_SuperBlob truncated"]
    sb_magic, sb_len, sb_count = struct.unpack_from(">III", sb, 0)
    if sb_magic != 0xFADE0CC0:
        errors.append(f"bad SuperBlob magic 0x{sb_magic:08x}")
    if sb_len > len(sb) or sb_count < 2:
        return False, [f"invalid SuperBlob len={sb_len} count={sb_count}"]

    slots: dict[int, int] = {}
    for i in range(sb_count):
        btype, boff = struct.unpack_from(">II", sb, 12 + i * 8)
        slots[btype] = boff
    if 0 not in slots or 5 not in slots:
        return False, [f"SuperBlob missing CodeDirectory(0) or Entitlements(5): {sorted(slots)}"]

    cd_off = slots[0]
    (
        cd_magic,
        cd_len,
        cd_ver,
        cd_flags,
        hash_off,
        ident_off,
        n_special,
        n_code,
        code_limit,
        hash_size,
        hash_type,
        platform,
        page_shift,
        _s2,
        _scatter,
        _team,
        _s3,
        _cl64,
        _exec_base,
        _exec_limit,
        execseg_flags,
    ) = struct.unpack_from(">IIIIIIIIIBBBBIIIIQQQQ", sb, cd_off)

    if cd_magic != 0xFADE0C02:
        errors.append(f"bad CodeDirectory magic 0x{cd_magic:08x}")
    if cd_ver != 0x00020400:
        errors.append(f"unexpected CodeDirectory version 0x{cd_ver:08x}")
    if (cd_flags & 0x00010002) != 0x00010002:
        errors.append(f"CodeDirectory flags missing CS_ADHOC|CS_RUNTIME: 0x{cd_flags:08x}")
    if (execseg_flags & 0x0051) != 0x0051:
        errors.append(f"execseg_flags missing MAIN_BINARY|JIT|ALLOW_UNSIGNED: 0x{execseg_flags:04x}")
    if hash_size != 32 or hash_type != 2 or platform != 0 or page_shift != 12:
        errors.append(f"unexpected hash params size={hash_size} type={hash_type} plat={platform} shift={page_shift}")
    if code_limit != cs_off:
        errors.append(f"codeLimit ({code_limit}) != cs_off ({cs_off})")
    expected_slots = (code_limit + 4095) // 4096
    if n_code != expected_slots:
        errors.append(f"nCodeSlots ({n_code}) != expected ({expected_slots})")
    if n_special < 5:
        errors.append(f"nSpecialSlots ({n_special}) < 5")
    if ident_off != 88 or cd_off + cd_len > sb_len:
        errors.append(f"invalid CodeDirectory bounds ident_off={ident_off} cd_len={cd_len} sb_len={sb_len}")

    ent_off = slots[5]
    ent_magic, ent_len = struct.unpack_from(">II", sb, ent_off)
    if ent_magic != 0xFADE7171 or ent_off + ent_len > sb_len:
        errors.append(f"invalid Entitlements blob magic=0x{ent_magic:08x} len={ent_len}")
    else:
        ent_blob = sb[ent_off : ent_off + ent_len]
        try:
            ent_dict = plistlib.loads(ent_blob[8:])
        except Exception as exc:  # noqa: BLE001
            errors.append(f"embedded entitlements plist failed to parse: {exc}")
            ent_dict = {}
        for key in REQUIRED_MACOS_ENTITLEMENTS:
            if ent_dict.get(key) is not True:
                errors.append(f"embedded entitlements plist missing <true/> for {key}")

        if n_special >= 5:
            slot5_off = cd_off + hash_off - 5 * 32
            got_ent = sb[slot5_off : slot5_off + 32]
            want_ent = hashlib.sha256(ent_blob).digest()
            if got_ent != want_ent:
                errors.append("CodeDirectory special slot -5 SHA-256 mismatch for entitlements blob")
            zeros_rest = sb[slot5_off + 32 : slot5_off + 5 * 32]
            if zeros_rest != b"\x00" * (4 * 32):
                errors.append("CodeDirectory special slots -4..-1 must be zero")

    page_size = 1 << page_shift
    for p in range(n_code):
        start = p * page_size
        chunk = raw[start : min(start + page_size, code_limit)]
        want = hashlib.sha256(chunk).digest()
        got = sb[cd_off + hash_off + p * 32 : cd_off + hash_off + (p + 1) * 32]
        if got != want:
            errors.append(f"code page {p} SHA-256 mismatch")
            break

    return len(errors) == 0, errors


def build_poison_xcode_path(tmp_dir: Path) -> Path:
    """Create a clean bin dir with standard POSIX/Python tools plus FAILING poison xcode-tools shims."""
    bin_dir = tmp_dir / "poison_xcode_bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    for tool in (
        "sh", "bash", "python3", "env", "dirname", "basename", "pwd", "uname",
        "grep", "awk", "sed", "tr", "cat", "cp", "mv", "rm", "mkdir", "rmdir",
        "chmod", "install", "mktemp", "tar", "xz", "curl", "sha256sum", "shasum",
        "head", "tail", "wc", "ls", "sort", "find",
    ):
        found = shutil.which(tool)
        if found:
            dst = bin_dir / tool
            if not dst.exists():
                dst.symlink_to(found)
    for forbidden in (
        "codesign", "codesign_allocate", "xcrun", "xcode-select",
        "xcodebuild", "clang", "ldid", "rcodesign", "install_name_tool",
    ):
        shim = bin_dir / forbidden
        shim.write_text(
            f"#!/bin/sh\necho 'POISON_XCODE_TOOL_INVOKED: {forbidden}' >&2\nexit 99\n",
            encoding="utf-8",
        )
        shim.chmod(0o755)
    return bin_dir


class _QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:  # noqa: A002
        pass


def start_mock_http_server(root: Path) -> tuple[socketserver.TCPServer, str, threading.Thread]:
    handler = functools.partial(_QuietHandler, directory=str(root))
    socketserver.TCPServer.allow_reuse_address = True
    httpd = socketserver.TCPServer(("127.0.0.1", 0), handler)
    port = httpd.server_address[1]
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    return httpd, f"http://127.0.0.1:{port}", thread


def render_all_manifests(tmp_dir: Path, version: str = "0.9.1") -> Path:
    sums_path = tmp_dir / "SHA256SUMS.txt"
    files = [
        (f"zedpl-v{version}-x86_64-linux.tar.xz", "1" * 64),
        (f"zedpl-v{version}-aarch64-linux.tar.xz", "2" * 64),
        (f"zedpl-v{version}-x86_64-macos.tar.xz", "3" * 64),
        (f"zedpl-v{version}-aarch64-macos.tar.xz", "4" * 64),
        (f"zedpl-v{version}-x86_64-windows.zip", "5" * 64),
        (f"zedpl-v{version}-aarch64-windows.zip", "6" * 64),
    ]
    sums_path.write_text("".join(f"{h}  {f}\n" for f, h in files), encoding="utf-8")
    out_dir = tmp_dir / "rendered"
    proc = run_cmd(["node", str(RENDER_SCRIPT), f"v{version}", str(sums_path), str(out_dir), "abc1234"], cwd=REPO_ROOT)
    if proc.returncode != 0:
        raise AssertionError(f"render_channel_manifests.mjs failed: {proc.stderr}")
    return out_dir


def make_synthetic_release_tarball(
    out_dir: Path,
    version: str,
    target: str,
    dylib_ext: str,
    *,
    include_cross: bool = True,
    broken_cross: bool = False,
    include_pure_rt: bool = True,
    backend_stems: tuple[str, ...] = CANONICAL_12_STEMS,
    poison_bin_subdir: str | None = None,
    symlink_zedi: bool = False,
    ver_banner: str | None = None,
) -> tuple[Path, str]:
    top_name = f"zedpl-v{version}-{target}"
    stage = tempfile.mkdtemp(dir=str(out_dir), prefix="_tarstage_")
    try:
        top = Path(stage) / top_name
        bin_dir = top / "bin"
        bin_dir.mkdir(parents=True, exist_ok=True)
        banner = ver_banner or version
        bins = FOUR_BINS if include_cross else ("zedc", "zedi", "zedsh")
        for b in bins:
            if b == "zedi" and symlink_zedi:
                (bin_dir / "zedi").symlink_to("zedc")
                continue
            p = bin_dir / b
            if b == "zedc-cross" and broken_cross:
                p.write_text("#!/usr/bin/env sh\nexit 77\n", encoding="utf-8")
            else:
                p.write_text(f"#!/usr/bin/env sh\necho \"{b} {banner}\"\n", encoding="utf-8")
            p.chmod(0o755)

        if include_pure_rt:
            rt_dir = top / "lib/zed/rt"
            rt_dir.mkdir(parents=True, exist_ok=True)
            (rt_dir / "libzed_rt_pure.a").write_bytes(b"!<arch>\nPURE_RT_" + banner.encode())
            (rt_dir / "zed_start.o").write_bytes(make_elf64_stub(0x3E, is_shared=False))

        if backend_stems:
            be_dir = top / "lib/zed/backends"
            be_dir.mkdir(parents=True, exist_ok=True)
            for stem in backend_stems:
                be = be_dir / f"{stem}{dylib_ext}"
                be.write_bytes(make_elf64_stub(0x3E, is_shared=True) + f"_{stem}_{banner}".encode())
                be.chmod(0o755)

        if poison_bin_subdir:
            bad = bin_dir / poison_bin_subdir / "zed/backends"
            bad.mkdir(parents=True, exist_ok=True)
            (bad / f"libzed_be_x64{dylib_ext}").write_bytes(b"POISON")

        (top / "LICENSE").write_text("MIT License\n", encoding="utf-8")
        arc_path = out_dir / f"{top_name}.tar.xz"
        with tarfile.open(arc_path, "w:xz") as tf:
            tf.add(top, arcname=top_name)
        digest = hashlib.sha256(arc_path.read_bytes()).hexdigest()
        return arc_path, digest
    finally:
        shutil.rmtree(stage, ignore_errors=True)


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
        (rdir / "libzed_rt_pure.a").write_bytes(b"!<arch>\nPURE_RT_091")
        (rdir / "zed_start.o").write_bytes(
            make_elf64_stub(emach, is_shared=False) if (elf_stubs and emach is not None) else b"ZED_START_OBJ_091"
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


# ============================================================================
# Mirror of `zed/selfhost/zedc_full/os_dynlib.zed` (`collect_backend_search_dirs`)
# for empirical parity verification across all 16 packaging channel layouts.
# ============================================================================
def _normalize_dir_path(raw: str) -> str:
    if not raw:
        return ""
    s = raw.replace("\\", "/")
    s = re.sub(r"/+", "/", s)
    if len(s) <= 1 or (len(s) == 3 and s[0].isalpha() and s[1:3] == ":/"):
        return s
    return s[:-1] if s.endswith("/") else s


def _parent_dir_clean(raw: str) -> str:
    norm = _normalize_dir_path(raw)
    if not norm or norm == "/" or (len(norm) == 3 and norm[0].isalpha() and norm[1:3] == ":/"):
        return ""
    pos = norm.rfind("/")
    if pos < 0:
        return ""
    if pos == 0:
        return "/"
    if pos == 2 and norm[0].isalpha() and norm[1] == ":":
        return norm[:3]
    return norm[:pos]


def _join_backend_path(dir_p: str, rel: str) -> str:
    d = _normalize_dir_path(dir_p)
    if not d or d == ".":
        return rel
    if not rel:
        return d
    if d == "/" or (len(d) == 3 and d[0].isalpha() and d[1:3] == ":/"):
        return d + rel
    return d + "/" + rel


def _backend_prefix_from_exe_dir(exe_dir: str) -> str:
    d = _normalize_dir_path(exe_dir)
    if not d:
        return ""
    if d in ("bin", "./bin"):
        return ""
    if d == "/bin":
        return "/"
    if d == ".":
        return ".."
    if d == "/" or (len(d) == 3 and d[0].isalpha() and d[1:3] == ":/"):
        return d
    if d.endswith("/bin"):
        stem = d[:-4]
        if not stem:
            return "/"
        if len(stem) == 2 and stem[0].isalpha() and stem[1] == ":":
            return stem + "/"
        return stem
    return _parent_dir_clean(d)


def zedc_cross_collect_search_dirs(
    exe_path: str,
    *,
    explicit_dir: str = "",
    env_backend_dir: str = "",
) -> list[str]:
    """Exact mirror of `collect_backend_search_dirs` in `zed/selfhost/zedc_full/os_dynlib.zed`."""
    dirs: list[str] = []

    def push_unique(val: str) -> None:
        n = _normalize_dir_path(val)
        if n and n not in dirs:
            dirs.append(n)

    push_unique(explicit_dir)
    push_unique(env_backend_dir)
    exe_dir = _parent_dir_clean(exe_path)
    if exe_dir:
        pfx = _backend_prefix_from_exe_dir(exe_dir)
        push_unique(_join_backend_path(pfx, "lib64/zed/backends"))
        push_unique(_join_backend_path(pfx, "lib/zed/backends"))
        push_unique(_join_backend_path(exe_dir, "backends"))
    return dirs


class Test60vAllInstallersLibdirsAndMacosJit(unittest.TestCase):
    """Comprehensive pre-v0.9.1 packaging, non-bin/lib, and zero-xcode macOS JIT audit."""

    def test_01_zero_stale_branding_and_zero_xcode_tools_in_packaging(self) -> None:
        self.assertEqual(
            INSTALL_SH.read_bytes(),
            SITE_INSTALL_SH.read_bytes(),
            "packaging/install.sh must remain byte-identical to docs/site/install.sh",
        )
        self.assertEqual(
            INSTALL_PS1.read_bytes(),
            SITE_INSTALL_PS1.read_bytes(),
            "packaging/install.ps1 must remain byte-identical to docs/site/install.ps1",
        )

        scanned = 0
        for p in sorted(PACKAGING_DIR.rglob("*")):
            if not p.is_file() or "node_modules" in p.parts:
                continue
            try:
                txt = p.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                continue
            scanned += 1
            for lineno, line in enumerate(txt.splitlines(), 1):
                self.assertIsNone(
                    FORBIDDEN_BRAND_RE.search(line),
                    f"Stale legacy branding in {p.relative_to(REPO_ROOT)}:{lineno}: {line.strip()}",
                )
        self.assertGreaterEqual(scanned, 30, "expected >= 30 text files under packaging/")

        # User-facing installers & packaging builders must NEVER invoke xcode-tools / codesign.
        for rel in (
            "packaging/install.sh",
            "packaging/homebrew/zedpl.rb.tmpl",
            "packaging/mise-asdf/bin/install",
            "packaging/setup-zed/action.yml",
            "packaging/npm/build_npm_packages.mjs",
            "packaging/pypi/build_wheels.mjs",
        ):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            m = FORBIDDEN_XCODE_TOOLS_RE.search(txt)
            self.assertIsNone(m, f"{rel} must never reference xcode-tools/codesign ({m.group(0) if m else ''})")

        # Fail-closed checks in render_channel_manifests.mjs: stale branding & bin/./lib rejected.
        with tempfile.TemporaryDirectory(prefix="60v_render_neg_") as td:
            fake_repo = Path(td) / "repo"
            shutil.copytree(PACKAGING_DIR, fake_repo / "packaging")
            sums = Path(td) / "SHA256SUMS.txt"
            sums.write_text(
                "".join(
                    f"{'a' * 64}  zedpl-v0.9.1-{t}\n"
                    for t in (
                        "x86_64-linux.tar.xz",
                        "aarch64-linux.tar.xz",
                        "x86_64-macos.tar.xz",
                        "aarch64-macos.tar.xz",
                        "x86_64-windows.zip",
                        "aarch64-windows.zip",
                    )
                ),
                encoding="utf-8",
            )
            # Poison scoop notes with stale branding -> MUST fail closed
            scoop_tmpl = fake_repo / "packaging/scoop/zedpl.json.tmpl"
            orig_scoop = scoop_tmpl.read_text(encoding="utf-8")
            bad_brand = "zed" + "lang"
            scoop_tmpl.write_text(orig_scoop.replace("zedpl.org", f"{bad_brand}.org"), encoding="utf-8")
            r_brand = run_cmd(
                ["node", str(fake_repo / "packaging/render_channel_manifests.mjs"), "v0.9.1", str(sums), str(Path(td) / "out1")],
                cwd=fake_repo,
            )
            self.assertNotEqual(r_brand.returncode, 0, "render_channel_manifests.mjs must reject stale branding")
            scoop_tmpl.write_text(orig_scoop, encoding="utf-8")

            # Poison aur PKGBUILD with bin/./lib -> MUST fail closed
            aur_tmpl = fake_repo / "packaging/aur/PKGBUILD.tmpl"
            orig_aur = aur_tmpl.read_text(encoding="utf-8")
            aur_tmpl.write_text(orig_aur + "\n# bin/./lib/zed/backends\n", encoding="utf-8")
            r_binlib = run_cmd(
                ["node", str(fake_repo / "packaging/render_channel_manifests.mjs"), "v0.9.1", str(sums), str(Path(td) / "out2")],
                cwd=fake_repo,
            )
            self.assertNotEqual(r_binlib.returncode, 0, "render_channel_manifests.mjs must reject bin/./lib")

    def test_02_install_sh_4bins_non_bin_lib_normalization_rollback_and_zero_xcode(self) -> None:
        target, dylib_ext = detect_host_target()
        version = "0.9.1"
        with tempfile.TemporaryDirectory(prefix="60v_install_sh_") as td:
            tmp = Path(td)
            poison_path = build_poison_xcode_path(tmp)

            srv_good = tmp / "srv_good"
            srv_broken = tmp / "srv_broken"
            srv_poison = tmp / "srv_poison"
            srv_nocross = tmp / "srv_nocross"
            for d in (srv_good, srv_broken, srv_poison, srv_nocross):
                d.mkdir()

            arc_g, dig_g = make_synthetic_release_tarball(srv_good, version, target, dylib_ext, ver_banner="0.9.1")
            (srv_good / "SHA256SUMS.txt").write_text(f"{dig_g}  {arc_g.name}\n", encoding="utf-8")

            arc_b, dig_b = make_synthetic_release_tarball(
                srv_broken, version, target, dylib_ext, broken_cross=True, ver_banner="0.9.2"
            )
            (srv_broken / "SHA256SUMS.txt").write_text(f"{dig_b}  {arc_b.name}\n", encoding="utf-8")

            arc_p, dig_p = make_synthetic_release_tarball(
                srv_poison, version, target, dylib_ext, poison_bin_subdir="lib"
            )
            (srv_poison / "SHA256SUMS.txt").write_text(f"{dig_p}  {arc_p.name}\n", encoding="utf-8")

            arc_nc, dig_nc = make_synthetic_release_tarball(
                srv_nocross, version, target, dylib_ext, include_cross=False
            )
            (srv_nocross / "SHA256SUMS.txt").write_text(f"{dig_nc}  {arc_nc.name}\n", encoding="utf-8")

            httpd_g, url_g, _ = start_mock_http_server(srv_good)
            httpd_b, url_b, _ = start_mock_http_server(srv_broken)
            httpd_p, url_p, _ = start_mock_http_server(srv_poison)
            httpd_nc, url_nc, _ = start_mock_http_server(srv_nocross)
            try:
                base_env = {
                    "PATH": str(poison_path),
                    "LC_ALL": "C",
                    "ZED_VERSION": f"v{version}",
                    "ZED_DOWNLOAD_BASE_URL": url_g,
                    "ZED_REQUIRE_CROSS": "1",
                    "ZED_REQUIRE_PURE_RT": "1",
                    "ZED_REQUIRE_BACKENDS": "1",
                }

                # 2a. Default ~/.local/bin + messy trailing-slash / dot variants (with poison xcode-tools on PATH!)
                for label, raw_inst in (
                    ("default_home", None),
                    ("trailing_slashes", "{home}/custom/bin///"),
                    ("trailing_dot", "{home}/custom/bin/."),
                    ("interior_dot_slashes", "{home}/custom//./bin/./"),
                ):
                    home = tmp / f"home_{label}"
                    home.mkdir()
                    env = dict(base_env, HOME=str(home))
                    if raw_inst is not None:
                        env["ZED_INSTALL_DIR"] = raw_inst.format(home=home)
                    r = run_cmd(["sh", str(INSTALL_SH)], env=env)
                    self.assertEqual(r.returncode, 0, f"{label} install.sh failed: {r.stderr}")
                    self.assertNotIn("POISON_XCODE_TOOL_INVOKED", r.stderr)

                    prefix = home / ".local" if raw_inst is None else home / "custom"
                    bin_dir = prefix / "bin"
                    rt_dir = prefix / "lib/zed/rt"
                    be_dir = prefix / "lib/zed/backends"
                    self.assertFalse((bin_dir / "lib").exists(), f"{label}: forbidden bin/lib created!")
                    self.assertFalse((bin_dir / "lib64").exists(), f"{label}: forbidden bin/lib64 created!")
                    for tool in FOUR_BINS:
                        tp = bin_dir / tool
                        self.assertTrue(tp.is_file() and not tp.is_symlink(), f"{label}: missing standalone {tool}")
                        vr = run_cmd([str(tp), "--version"])
                        self.assertEqual(vr.returncode, 0)
                        self.assertEqual(vr.stdout.strip(), f"{tool} 0.9.1")
                    self.assertTrue((rt_dir / "libzed_rt_pure.a").is_file())
                    self.assertTrue((rt_dir / "zed_start.o").is_file())
                    for stem in CANONICAL_12_STEMS:
                        self.assertTrue(
                            (be_dir / f"{stem}{dylib_ext}").is_file(),
                            f"{label}: missing {be_dir}/{stem}{dylib_ext}",
                        )

                # 2b. Broken zedc-cross --version must fail closed and leave previous 0.9.1 intact
                home_rb = tmp / "home_default_home"
                r_rb = run_cmd(
                    ["sh", str(INSTALL_SH)],
                    env=dict(base_env, HOME=str(home_rb), ZED_DOWNLOAD_BASE_URL=url_b),
                )
                self.assertNotEqual(r_rb.returncode, 0, "broken zedc-cross must fail closed")
                for tool in FOUR_BINS:
                    vr = run_cmd([str(home_rb / ".local/bin" / tool), "--version"])
                    self.assertEqual(vr.stdout.strip(), f"{tool} 0.9.1", f"rollback failed for {tool}")

                # 2c. Negative bin/lib & bin/lib64 overrides & poisoned archives MUST fail closed
                home_neg = tmp / "home_neg"
                home_neg.mkdir()
                for bad_lib in (
                    f"{home_neg}/p/bin/lib/zed/backends",
                    f"{home_neg}/p/bin///lib/zed/backends",
                    f"{home_neg}/p/bin/./lib/zed/backends",
                    f"{home_neg}/p/bin/lib64/zed/backends",
                ):
                    r_bad = run_cmd(
                        ["sh", str(INSTALL_SH)],
                        env=dict(
                            base_env,
                            HOME=str(home_neg),
                            ZED_INSTALL_DIR=f"{home_neg}/p/bin",
                            ZED_LIB_DIR=bad_lib,
                        ),
                    )
                    self.assertNotEqual(r_bad.returncode, 0, f"install.sh must reject ZED_LIB_DIR={bad_lib}")
                    self.assertFalse((home_neg / "p/bin/lib").exists())
                    self.assertFalse((home_neg / "p/bin/lib64").exists())

                r_p = run_cmd(
                    ["sh", str(INSTALL_SH)],
                    env=dict(base_env, HOME=str(home_neg), ZED_DOWNLOAD_BASE_URL=url_p),
                )
                self.assertNotEqual(r_p.returncode, 0, "install.sh must reject archive containing bin/lib")

                r_nc = run_cmd(
                    ["sh", str(INSTALL_SH)],
                    env=dict(base_env, HOME=str(home_neg), ZED_DOWNLOAD_BASE_URL=url_nc),
                )
                self.assertNotEqual(r_nc.returncode, 0, "install.sh must reject missing zedc-cross under ZED_REQUIRE_CROSS=1")
            finally:
                for srv in (httpd_g, httpd_b, httpd_p, httpd_nc):
                    srv.shutdown()
                    srv.server_close()

    def test_03_windows_channels_ps1_scoop_chocolatey_winget(self) -> None:
        ps1 = INSTALL_PS1.read_text(encoding="utf-8")
        for tok in (
            "zedc.exe",
            "zedc-cross.exe",
            "zedi.exe",
            "zedsh.exe",
            r"lib\zed\rt\libzed_rt_pure.a",
            r"lib\zed\rt\zed_start.o",
            r"lib\zed\backends",
            r"Join-Path $PrefixDir",
            "\\bin\\lib\\",
            "\\bin\\lib64\\",
            "DoNotExpandEnvironmentNames",
            "REG_EXPAND_SZ",
        ):
            self.assertIn(tok, ps1, f"packaging/install.ps1 missing {tok!r}")
        self.assertNotIn(r'Join-Path $InstallDir "lib\zed\backends"', ps1)
        self.assertNotIn('-notlike "*$InstallDir*"', ps1)

        with tempfile.TemporaryDirectory(prefix="60v_win_") as td:
            rendered = render_all_manifests(Path(td), "0.9.1")

            # Scoop
            scoop = json.loads((rendered / "scoop/bucket/zedpl.json").read_text(encoding="utf-8"))
            self.assertEqual(
                scoop["bin"],
                [r"bin\zedc.exe", r"bin\zedc-cross.exe", r"bin\zedi.exe", r"bin\zedsh.exe"],
            )
            self.assertEqual(scoop["architecture"]["64bit"]["extract_dir"], "zedpl-v0.9.1-x86_64-windows")
            self.assertEqual(scoop["architecture"]["arm64"]["extract_dir"], "zedpl-v0.9.1-aarch64-windows")
            self.assertIn(r"lib\zed\backends", scoop["notes"])
            self.assertIn(r"lib\zed\rt", scoop["notes"])

            # Chocolatey
            nuspec_xml = (rendered / "chocolatey/zedpl.nuspec").read_text(encoding="utf-8")
            ET.fromstring(nuspec_xml)
            self.assertIn("zedc-cross", nuspec_xml)
            self.assertIn("lib/zed/backends", nuspec_xml)

            choco_ps1 = (rendered / "chocolatey/tools/chocolateyinstall.ps1").read_text(encoding="utf-8")
            for b in FOUR_BINS:
                self.assertIn(f"'{b}.exe'", choco_ps1)
            for stem in CANONICAL_12_STEMS:
                self.assertIn(f"'{stem}'", choco_ps1)
            self.assertIn("Join-Path $binDir 'lib'", choco_ps1)
            self.assertIn("Join-Path $binDir 'lib64'", choco_ps1)
            self.assertIn("ReparsePoint", choco_ps1)
            self.assertIn(r"lib\zed\backends", choco_ps1)
            self.assertIn(r"lib\zed\rt\libzed_rt_pure.a", choco_ps1)
            self.assertIn(r"lib\zed\rt\zed_start.o", choco_ps1)

        # WinGet
        if yaml is not None:
            for wf_path in (RELEASE_YML, SINGLE_CHANNEL_YML):
                doc = yaml.safe_load(wf_path.read_text(encoding="utf-8"))
                job = doc["jobs"]["publish_winget"]
                steps = job["steps"]
                self.assertTrue(
                    any(
                        isinstance(s.get("with"), dict)
                        and s["with"].get("identifier") == "ZedPL.Zed"
                        and s["with"].get("installers-regex") == r"zedpl-v.*-windows\.zip$"
                        for s in steps
                    ),
                    f"{wf_path.name}: publish_winget missing ZedPL.Zed Windows zip config",
                )
            rel_winget_runs = "\n".join(
                str(s.get("run", ""))
                for s in yaml.safe_load(RELEASE_YML.read_text(encoding="utf-8"))["jobs"]["publish_winget"]["steps"]
            )
            for req in ("bin/zedc.exe", "bin/zedc-cross.exe", "lib/zed/backends/libzed_be_", "lib/zed/backends/libzed_os_"):
                self.assertIn(req, rel_winget_runs)

    def test_04_rpm_copr_and_deb_nfpm_live_rpmbuild(self) -> None:
        # 4a. nfpm.yaml (DEB -> /usr/lib/zed/backends/, RPM -> /usr/lib64/zed/backends/)
        self.assertIsNotNone(yaml, "PyYAML required")
        nfpm = yaml.safe_load(NFPM_YAML.read_text(encoding="utf-8"))
        contents = nfpm["contents"]
        dsts = {c["dst"] for c in contents}
        for b in FOUR_BINS:
            self.assertIn(f"/usr/bin/{b}", dsts)
        self.assertIn("/usr/lib/zed/rt/libzed_rt_pure.a", dsts)
        self.assertIn("/usr/lib/zed/rt/zed_start.o", dsts)
        self.assertTrue(
            any(c.get("packager") == "deb" and c.get("dst") == "/usr/lib/zed/backends/" for c in contents),
            "nfpm.yaml missing DEB /usr/lib/zed/backends/",
        )
        self.assertTrue(
            any(c.get("packager") == "rpm" and c.get("dst") == "/usr/lib64/zed/backends/" for c in contents),
            "nfpm.yaml missing RPM /usr/lib64/zed/backends/",
        )
        for c in contents:
            self.assertNotRegex(c["dst"], r"/bin/lib(64)?(/|$)")

        # 4b. COPR RPM spec: rpmspec --parse + LIVE rpmbuild -bb (positive & negative controls!)
        with tempfile.TemporaryDirectory(prefix="60v_rpm_") as td:
            tmp = Path(td)
            rendered = render_all_manifests(tmp, "0.9.1")
            spec_path = rendered / "copr/zedpl.spec"
            spec_txt = spec_path.read_text(encoding="utf-8")
            self.assertIn("%dir %{_prefix}/lib/zed", spec_txt)
            self.assertIn("%dir %{_prefix}/lib/zed/rt", spec_txt)
            self.assertIn("%dir %{_libdir}/zed", spec_txt)
            self.assertIn("%{_libdir}/zed/backends", spec_txt)

            if shutil.which("rpmspec"):
                rp = run_cmd(["rpmspec", "--parse", str(spec_path)])
                self.assertEqual(rp.returncode, 0, f"rpmspec --parse failed: {rp.stderr}")
                for b in FOUR_BINS:
                    self.assertIn(f"/usr/bin/{b}", rp.stdout)
                self.assertIn("%dir /usr/lib/zed", rp.stdout)
                self.assertIn("%dir /usr/lib/zed/rt", rp.stdout)
                self.assertIn("/usr/lib/zed/rt/libzed_rt_pure.a", rp.stdout)
                self.assertIn("/usr/lib/zed/rt/zed_start.o", rp.stdout)
                self.assertIn("/usr/lib64/zed/backends", rp.stdout)

            if shutil.which("rpmbuild") and shutil.which("rpm"):
                arch = os.uname().machine
                if arch in ("x86_64", "aarch64"):
                    topdir = tmp / "rpmbuild"
                    for sub in ("BUILD", "RPMS", "SOURCES", "SPECS", "SRPMS"):
                        (topdir / sub).mkdir(parents=True, exist_ok=True)
                    # Stage both Source0 (x86_64) & Source1 (aarch64) tarballs
                    for a in ("x86_64", "aarch64"):
                        make_synthetic_release_tarball(topdir / "SOURCES", "0.9.1", f"{a}-linux", ".so")

                    rb = run_cmd(
                        [
                            "rpmbuild",
                            "--define", f"_topdir {topdir}",
                            "--define", "_binaries_in_noarch_packages_terminate_build 0",
                            "--define", "__os_install_post %{nil}",
                            "--define", "AutoReqProv no",
                            "-bb",
                            str(spec_path),
                        ]
                    )
                    self.assertEqual(rb.returncode, 0, f"rpmbuild -bb failed:\n{rb.stdout}\n{rb.stderr}")
                    rpms = list((topdir / "RPMS").rglob("*.rpm"))
                    self.assertEqual(len(rpms), 1, f"expected 1 built RPM, got {rpms}")
                    ql = run_cmd(["rpm", "-qlp", str(rpms[0])])
                    self.assertEqual(ql.returncode, 0, f"rpm -qlp failed: {ql.stderr}")
                    rpm_files = set(ql.stdout.splitlines())
                    for b in FOUR_BINS:
                        self.assertIn(f"/usr/bin/{b}", rpm_files)
                    self.assertIn("/usr/lib/zed", rpm_files, "RPM must own /usr/lib/zed directory")
                    self.assertIn("/usr/lib/zed/rt", rpm_files)
                    self.assertIn("/usr/lib/zed/rt/libzed_rt_pure.a", rpm_files)
                    self.assertIn("/usr/lib/zed/rt/zed_start.o", rpm_files)
                    self.assertIn("/usr/lib64/zed", rpm_files)
                    self.assertIn("/usr/lib64/zed/backends", rpm_files)
                    for stem in CANONICAL_12_STEMS:
                        self.assertIn(f"/usr/lib64/zed/backends/{stem}.so", rpm_files)
                    self.assertFalse(any("/bin/lib" in f for f in rpm_files), "RPM must NEVER contain /usr/bin/lib")

                    # Negative control: poisoned bin/lib inside Source tarball -> rpmbuild MUST fail closed!
                    topdir_bad = tmp / "rpmbuild_bad"
                    for sub in ("BUILD", "RPMS", "SOURCES", "SPECS", "SRPMS"):
                        (topdir_bad / sub).mkdir(parents=True, exist_ok=True)
                    for a in ("x86_64", "aarch64"):
                        make_synthetic_release_tarball(
                            topdir_bad / "SOURCES", "0.9.1", f"{a}-linux", ".so", poison_bin_subdir="lib"
                        )
                    rb_bad = run_cmd(
                        [
                            "rpmbuild",
                            "--define", f"_topdir {topdir_bad}",
                            "--define", "__os_install_post %{nil}",
                            "-bb",
                            str(spec_path),
                        ]
                    )
                    self.assertNotEqual(rb_bad.returncode, 0, "COPR RPM spec must fail closed on poisoned bin/lib tarball")

    def test_05_homebrew_formula_syntax_and_live_ruby_install_harness(self) -> None:
        self.assertIsNotNone(shutil.which("ruby"), "ruby required to verify Homebrew formula")
        with tempfile.TemporaryDirectory(prefix="60v_brew_") as td:
            tmp = Path(td)
            rendered = render_all_manifests(tmp, "0.9.1")
            rb_path = rendered / "homebrew/Formula/zedpl.rb"

            rc_syn = run_cmd(["ruby", "-c", str(rb_path)])
            self.assertEqual(rc_syn.returncode, 0, f"ruby -c failed: {rc_syn.stderr}")

            harness = tmp / "brew_harness.rb"
            harness.write_text(
                r"""
require "fileutils"
require "pathname"

$is_mac = ENV["SIM_OS"] == "macos"
$cellar_prefix = Pathname.new(ENV.fetch("SIM_PREFIX"))

module OS
  def self.mac?
    $is_mac
  end
end

class DirInstaller
  def initialize(path)
    @path = Pathname.new(path)
  end

  def /(sub)
    DirInstaller.new(@path.join(sub))
  end

  def to_path
    @path.to_s
  end

  def to_s
    @path.to_s
  end

  def install(*items)
    FileUtils.mkdir_p(@path)
    items.flatten.each do |src|
      FileUtils.cp(src, @path.join(File.basename(src)))
    end
  end
end

class Formula
  def self.desc(*); end
  def self.homepage(*); end
  def self.version(*); end
  def self.license(*); end
  def self.url(*); end
  def self.sha256(*); end
  def self.on_macos(&blk); blk.call; end
  def self.on_linux(&blk); blk.call; end
  def self.on_arm(&blk); blk.call; end
  def self.on_intel(&blk); blk.call; end
  def self.test(&blk); end

  def bin
    DirInstaller.new($cellar_prefix.join("bin"))
  end

  def lib
    DirInstaller.new($cellar_prefix.join("lib"))
  end

  def odie(msg)
    $stderr.puts("ODIE: #{msg}")
    exit(42)
  end
end

load ARGV[0]
Dir.chdir(ARGV[1]) do
  Zedpl.new.install
end
""",
                encoding="utf-8",
            )

            for sim_os, dext in (("macos", ".dylib"), ("linux", ".so")):
                src_dir = tmp / f"brew_src_{sim_os}"
                prefix = tmp / f"brew_prefix_{sim_os}"
                (src_dir / "bin").mkdir(parents=True)
                (src_dir / "lib/zed/rt").mkdir(parents=True)
                (src_dir / "lib/zed/backends").mkdir(parents=True)
                for tool in FOUR_BINS:
                    p = src_dir / "bin" / tool
                    p.write_text(f"BIN_{tool}_{sim_os}", encoding="utf-8")
                    p.chmod(0o755)
                (src_dir / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"!<arch>\nRT")
                (src_dir / "lib/zed/rt/zed_start.o").write_bytes(b"START")
                for stem in CANONICAL_12_STEMS:
                    (src_dir / f"lib/zed/backends/{stem}{dext}").write_bytes(f"BE_{stem}".encode())

                r_ok = run_cmd(
                    ["ruby", str(harness), str(rb_path), str(src_dir)],
                    env=dict(os.environ, SIM_OS=sim_os, SIM_PREFIX=str(prefix)),
                )
                self.assertEqual(r_ok.returncode, 0, f"Homebrew {sim_os} install failed: {r_ok.stderr}")
                for tool in FOUR_BINS:
                    self.assertTrue((prefix / "bin" / tool).is_file())
                self.assertTrue((prefix / "lib/zed/rt/libzed_rt_pure.a").is_file())
                self.assertTrue((prefix / "lib/zed/rt/zed_start.o").is_file())
                for stem in CANONICAL_12_STEMS:
                    self.assertTrue((prefix / f"lib/zed/backends/{stem}{dext}").is_file())
                self.assertFalse((prefix / "bin/lib").exists())
                self.assertFalse((prefix / "bin/lib64").exists())

                # Negative: poisoned bin/lib64 -> MUST fail closed
                (src_dir / "bin/lib64").mkdir()
                r_bad_dir = run_cmd(
                    ["ruby", str(harness), str(rb_path), str(src_dir)],
                    env=dict(os.environ, SIM_OS=sim_os, SIM_PREFIX=str(tmp / f"bad_{sim_os}")),
                )
                self.assertEqual(r_bad_dir.returncode, 42, f"Homebrew {sim_os} must reject bin/lib64")
                (src_dir / "bin/lib64").rmdir()

                # Negative: symlinked zedi -> MUST fail closed
                (src_dir / "bin/zedi").unlink()
                (src_dir / "bin/zedi").symlink_to("zedc")
                r_sym = run_cmd(
                    ["ruby", str(harness), str(rb_path), str(src_dir)],
                    env=dict(os.environ, SIM_OS=sim_os, SIM_PREFIX=str(tmp / f"sym_{sim_os}")),
                )
                self.assertEqual(r_sym.returncode, 42, f"Homebrew {sim_os} must reject symlinked zedi")

    def test_06_arch_aur_omarchy_pkgbuild_and_build_arch_packages_negative_controls(self) -> None:
        with tempfile.TemporaryDirectory(prefix="60v_arch_") as td:
            tmp = Path(td)
            rendered = render_all_manifests(tmp, "0.9.1")

            # 6a. AUR & Omarchy PKGBUILD positive + fail-closed checks (incl. 0-byte RT silent-skip bug fix!)
            for rel in ("aur/PKGBUILD", "omarchy/PKGBUILD"):
                pb = rendered / rel
                src = tmp / f"src_{rel.replace('/', '_')}"
                top = src / "zedpl-v0.9.1-x86_64-linux"
                (top / "bin").mkdir(parents=True)
                (top / "lib/zed/rt").mkdir(parents=True)
                (top / "lib/zed/backends").mkdir(parents=True)
                for b in FOUR_BINS:
                    (top / "bin" / b).write_text(f"BIN_{b}", encoding="utf-8")
                (top / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"!<arch>\n")
                (top / "lib/zed/rt/zed_start.o").write_bytes(b"OBJ")
                for s in CANONICAL_12_STEMS:
                    (top / f"lib/zed/backends/{s}.so").write_bytes(b"SO_" + s.encode())
                (top / "LICENSE").write_text("MIT\n", encoding="utf-8")

                pkg_ok = tmp / f"pkg_ok_{rel.replace('/', '_')}"
                r_ok = run_cmd(
                    ["bash", "-euo", "pipefail", "-c", 'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package', "_", str(pb), str(src), str(pkg_ok)]
                )
                self.assertEqual(r_ok.returncode, 0, f"{rel} package() failed: {r_ok.stderr}")
                self.assertTrue((pkg_ok / "usr/lib/zed/rt/libzed_rt_pure.a").is_file())
                self.assertTrue((pkg_ok / "usr/lib/zed/rt/zed_start.o").is_file())
                for s in CANONICAL_12_STEMS:
                    self.assertTrue((pkg_ok / f"usr/lib/zed/backends/{s}.so").is_file())
                self.assertFalse((pkg_ok / "usr/bin/lib").exists())

                # Negative: 0-byte libzed_rt_pure.a + missing zed_start.o MUST fail closed (no silent skip!)
                (top / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"")
                (top / "lib/zed/rt/zed_start.o").unlink()
                r_empty_rt = run_cmd(
                    ["bash", "-euo", "pipefail", "-c", 'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package', "_", str(pb), str(src), str(tmp / "pkg_empty_rt")]
                )
                self.assertNotEqual(r_empty_rt.returncode, 0, f"{rel} must fail closed on 0-byte/missing pure-Zed RT")
                (top / "lib/zed/rt/libzed_rt_pure.a").write_bytes(b"!<arch>\n")
                (top / "lib/zed/rt/zed_start.o").write_bytes(b"OBJ")

                # Negative: poisoned bin/lib64 -> MUST fail closed
                (top / "bin/lib64").mkdir()
                r_bad_lib = run_cmd(
                    ["bash", "-euo", "pipefail", "-c", 'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package', "_", str(pb), str(src), str(tmp / "pkg_bad_lib")]
                )
                self.assertNotEqual(r_bad_lib.returncode, 0, f"{rel} must reject bin/lib64")
                (top / "bin/lib64").rmdir()

            # 6b. build_arch_packages.sh rejects cross-OS .dll contamination in Linux backends!
            arch_bundle = tmp / "arch_bundle"
            shutil.copytree(rendered, arch_bundle / "dist-channels")
            stage_6_platforms(arch_bundle / "extracted")
            (arch_bundle / "extracted/x86_64-linux/lib/zed/backends/libzed_be_rogue.dll").write_bytes(b"MZ")
            r_dll = run_cmd(
                [
                    "bash", str(BUILD_ARCH_SCRIPT),
                    "--mode", "local", "--require-pure-rt", "--require-cross", "--require-backends",
                    "--tag", "v0.9.1", "--bundle-dir", str(arch_bundle), "--out-dir", str(tmp / "arch_out_dll"),
                    "--license", str(REPO_ROOT / "LICENSE"),
                ]
            )
            self.assertNotEqual(r_dll.returncode, 0, "build_arch_packages.sh must reject non-.so dynlibs on Linux")

    def test_07_npm_pypi_mise_setup_zed_docker_nix_wasi(self) -> None:
        with tempfile.TemporaryDirectory(prefix="60v_eco_") as td:
            tmp = Path(td)
            extracted = tmp / "extracted"
            stage_6_platforms(extracted, elf_stubs=False)

            # 7a. npm: pack + smoke + renamed symlink invocation of zedc-cross!
            out_npm = tmp / "npm_pkgs"
            out_tgz = tmp / "npm_tgz"
            r_npm = run_cmd(
                [
                    "bash", str(PACK_NPM_SCRIPT), "v0.9.1", str(extracted), str(out_npm), str(out_tgz),
                    "--require-pure-rt", "--require-cross", "--require-backends",
                ]
            )
            self.assertEqual(r_npm.returncode, 0, f"pack_and_smoke_test_npm.sh failed: {r_npm.stderr}")

            # Smoke-install and invoke bin/zedc-cross.js via a RENAMED symlink (proves hardcoded tool name!)
            smoke = tmp / "npm_symlink_smoke"
            smoke.mkdir()
            host_os = "darwin" if sys.platform == "darwin" else "linux"
            host_arch = "arm64" if os.uname().machine in ("arm64", "aarch64") else "x64"
            plat_tgz = next((out_tgz / "platforms").glob(f"zedpl-cli-{host_os}-{host_arch}-*.tgz"))
            cli_tgz = next((out_tgz / "cli").glob("zedpl-cli-*.tgz"))
            r_inst = run_cmd(
                ["npm", "--prefix", str(smoke), "install", "--no-audit", "--no-fund", "--omit=optional", str(plat_tgz), str(cli_tgz)]
            )
            self.assertEqual(r_inst.returncode, 0, f"npm install failed: {r_inst.stderr}")
            renamed_link = tmp / "my-custom-cross-alias"
            renamed_link.symlink_to(smoke / "node_modules/.bin/zedc-cross")
            r_alias = run_cmd([str(renamed_link), "--version"])
            self.assertEqual(r_alias.returncode, 0, f"renamed npm launcher symlink failed: {r_alias.stderr}")
            self.assertEqual(r_alias.stdout.strip(), "zedc-cross 0.9.1")

            # Negative: build_npm_packages.mjs rejects symlinked zedi -> zedc
            ext_sym = tmp / "ext_npm_sym"
            shutil.copytree(extracted, ext_sym)
            (ext_sym / "x86_64-linux/bin/zedi").unlink()
            (ext_sym / "x86_64-linux/bin/zedi").symlink_to("zedc")
            r_npm_sym = run_cmd(["node", str(BUILD_NPM_SCRIPT), "v0.9.1", str(ext_sym), str(tmp / "npm_bad_sym")])
            self.assertNotEqual(r_npm_sym.returncode, 0, "build_npm_packages.mjs must reject symlinked zedi")

            # 7b. PyPI wheels: rejects bin/lib64 AND symlinked zedi!
            ext_elf = tmp / "ext_elf"
            stage_6_platforms(ext_elf, elf_stubs=True)
            out_whl = tmp / "wheels_ok"
            r_whl = run_cmd(
                [
                    "node", str(BUILD_WHEELS_SCRIPT), "v0.9.1", str(ext_elf), str(out_whl),
                    "--require-pure-rt", "--require-cross", "--require-backends",
                ]
            )
            self.assertEqual(r_whl.returncode, 0, f"build_wheels.mjs failed: {r_whl.stderr}")

            mock_bin = tmp / "mock_readelf"
            mock_bin.mkdir()
            (mock_bin / "readelf").write_text(
                "#!/usr/bin/env sh\n"
                "echo \"Version needs section '.gnu.version_r' contains 1 entry:\"\n"
                "echo \"  0x0010:   Name: GLIBC_2.34  Flags: none  Version: 2\"\n",
                encoding="utf-8",
            )
            (mock_bin / "readelf").chmod(0o755)
            r_vw = run_cmd(
                [
                    "node", str(VERIFY_WHEELS_SCRIPT), "v0.9.1", str(out_whl),
                    "--require-elf", "--require-pure-rt", "--require-cross", "--require-backends",
                ],
                env=dict(os.environ, PATH=f"{mock_bin}:{os.environ.get('PATH', '')}"),
            )
            self.assertEqual(r_vw.returncode, 0, f"verify_wheels.mjs failed: {r_vw.stderr}")

            # Negative: bin/lib64 in PyPI inputs fails closed
            ext_bad64 = tmp / "ext_whl_lib64"
            shutil.copytree(ext_elf, ext_bad64)
            (ext_bad64 / "aarch64-linux/bin/lib64").mkdir()
            r_whl64 = run_cmd(["node", str(BUILD_WHEELS_SCRIPT), "v0.9.1", str(ext_bad64), str(tmp / "whl_bad64")])
            self.assertNotEqual(r_whl64.returncode, 0, "build_wheels.mjs must reject bin/lib64")

            # Negative: symlinked zedc-cross in PyPI inputs fails closed
            ext_wsym = tmp / "ext_whl_sym"
            shutil.copytree(ext_elf, ext_wsym)
            (ext_wsym / "x86_64-linux/bin/zedc-cross").unlink()
            (ext_wsym / "x86_64-linux/bin/zedc-cross").symlink_to("zedc")
            r_whlsym = run_cmd(["node", str(BUILD_WHEELS_SCRIPT), "v0.9.1", str(ext_wsym), str(tmp / "whl_badsym")])
            self.assertNotEqual(r_whlsym.returncode, 0, "build_wheels.mjs must reject symlinked zedc-cross")

            # 7c. mise-asdf: rejects uppercase BIN/LIB (macOS APFS) and normalizes messy ASDF_INSTALL_PATH
            target, dylib_ext = detect_host_target()
            srv = tmp / "mise_srv"
            srv.mkdir()
            arc, dig = make_synthetic_release_tarball(srv, "0.9.1", target, dylib_ext)
            (srv / "SHA256SUMS.txt").write_text(f"{dig}  {arc.name}\n", encoding="utf-8")
            shutil.copy2(INSTALL_SH, srv / "install.sh")
            httpd, base_url, _ = start_mock_http_server(srv)
            try:
                mise_ok = tmp / "mise_ok"
                r_m_ok = run_cmd(
                    ["sh", str(MISE_INSTALL_SCRIPT)],
                    env=dict(
                        os.environ,
                        ASDF_INSTALL_VERSION="0.9.1",
                        ASDF_INSTALL_PATH=f"{mise_ok}//./",
                        ZED_INSTALLER_URL=f"{base_url}/install.sh",
                        ZED_DOWNLOAD_BASE_URL=base_url,
                        ZED_REQUIRE_CROSS="1",
                        ZED_REQUIRE_PURE_RT="1",
                        ZED_REQUIRE_BACKENDS="1",
                    ),
                )
                self.assertEqual(r_m_ok.returncode, 0, f"mise-asdf messy path failed: {r_m_ok.stderr}")
                self.assertTrue((mise_ok / "lib/zed/rt/libzed_rt_pure.a").is_file())
                self.assertTrue((mise_ok / "lib/zed/rt/zed_start.o").is_file())
                for s in CANONICAL_12_STEMS:
                    self.assertTrue((mise_ok / f"lib/zed/backends/{s}{dylib_ext}").is_file())

                r_m_upper = run_cmd(
                    ["sh", str(MISE_INSTALL_SCRIPT)],
                    env=dict(
                        os.environ,
                        ASDF_INSTALL_VERSION="0.9.1",
                        ASDF_INSTALL_PATH=str(tmp / "mise_upper"),
                        ZED_INSTALLER_URL=f"{base_url}/install.sh",
                        ZED_DOWNLOAD_BASE_URL=base_url,
                        ZED_LIB_DIR=f"{tmp}/mise_upper/BIN/LIB/zed/backends",
                    ),
                )
                self.assertNotEqual(r_m_upper.returncode, 0, "mise-asdf must reject uppercase BIN/LIB (macOS APFS)")
            finally:
                httpd.shutdown()
                httpd.server_close()

            # 7d. setup-zed/action.yml exports BOTH ZED_LIB_DIR and ZED_BACKEND_DIR on Unix & Windows
            self.assertIsNotNone(yaml)
            action = yaml.safe_load(SETUP_ZED_ACTION.read_text(encoding="utf-8"))
            unix_step = next(s for s in action["runs"]["steps"] if s.get("shell") == "bash")
            win_step = next(s for s in action["runs"]["steps"] if s.get("shell") == "pwsh")
            self.assertIn("ZED_LIB_DIR=${ZED_LIB_DIR}", unix_step["run"])
            self.assertIn("ZED_BACKEND_DIR=${ZED_LIB_DIR}", unix_step["run"])
            self.assertIn("ZED_LIB_DIR=$($env:ZED_LIB_DIR)", win_step["run"])
            self.assertIn("ZED_BACKEND_DIR=$($env:ZED_LIB_DIR)", win_step["run"])

            # 7e. Dockerfile & Nix flake.nix structural checks
            dockerfile_txt = DOCKERFILE.read_text(encoding="utf-8")
            for b in FOUR_BINS:
                self.assertIn(f"COPY dist/oci/${{TARGETARCH}}/{b} /usr/local/bin/{b}", dockerfile_txt)
            self.assertIn("COPY dist/oci/${TARGETARCH}/lib/zed/ /usr/local/lib/zed/", dockerfile_txt)
            self.assertIn('test ! -L "/usr/local/bin/${b}"', dockerfile_txt)
            self.assertIn("/usr/local/lib/zed/backends/", dockerfile_txt)

            flake_txt = FLAKE_NIX.read_text(encoding="utf-8")
            for req in (
                "$out/bin/zedc",
                "$out/bin/zedc-cross",
                "$out/lib/zed/rt/libzed_rt_pure.a",
                "$out/lib/zed/rt/zed_start.o",
                "$out/lib/zed/backends",
                'test ! -e "$out_bin/lib"',
            ):
                self.assertIn(req, flake_txt)

    def test_08_zedc_cross_dynlib_discovery_parity_across_all_16_channels(self) -> None:
        """Prove `zedc-cross`'s `os_dynlib.zed` resolver discovers EVERY channel's exact dynlib dir."""
        cases = [
            # (channel_label, installed_exe_path, expected_backends_dir, env_backend_dir)
            ("install.sh default (~/.local/bin)", "/home/luke/.local/bin/zedc-cross", "/home/luke/.local/lib/zed/backends", ""),
            ("install.sh /usr/local/bin", "/usr/local/bin/zedc-cross", "/usr/local/lib/zed/backends", ""),
            ("RPM COPR / nfpm-rpm", "/usr/bin/zedc-cross", "/usr/lib64/zed/backends", ""),
            ("DEB nfpm-deb", "/usr/bin/zedc-cross", "/usr/lib/zed/backends", ""),
            ("Arch / AUR / Omarchy", "/usr/bin/zedc-cross", "/usr/lib/zed/backends", ""),
            ("Homebrew macOS ARM64 Cellar", "/opt/homebrew/Cellar/zedpl/0.9.1/bin/zedc-cross", "/opt/homebrew/Cellar/zedpl/0.9.1/lib/zed/backends", ""),
            ("Homebrew macOS ARM64 prefix", "/opt/homebrew/bin/zedc-cross", "/opt/homebrew/lib/zed/backends", ""),
            ("Homebrew macOS Intel Cellar", "/usr/local/Cellar/zedpl/0.9.1/bin/zedc-cross", "/usr/local/Cellar/zedpl/0.9.1/lib/zed/backends", ""),
            ("Homebrew Linuxbrew", "/home/linuxbrew/.linuxbrew/Cellar/zedpl/0.9.1/bin/zedc-cross", "/home/linuxbrew/.linuxbrew/Cellar/zedpl/0.9.1/lib/zed/backends", ""),
            ("Nix Flake store", "/nix/store/aaaa1111-zedpl-0.9.1/bin/zedc-cross", "/nix/store/aaaa1111-zedpl-0.9.1/lib/zed/backends", ""),
            ("Docker / GHCR OCI", "/usr/local/bin/zedc-cross", "/usr/local/lib/zed/backends", ""),
            ("mise / asdf", "/home/luke/.local/share/mise/installs/zedpl/0.9.1/bin/zedc-cross", "/home/luke/.local/share/mise/installs/zedpl/0.9.1/lib/zed/backends", ""),
            ("setup-zed Unix", "/runner/temp/zedpl/bin/zedc-cross", "/runner/temp/zedpl/lib/zed/backends", "/runner/temp/zedpl/lib/zed/backends"),
            ("setup-zed Windows", r"C:\runner\temp\zedpl\bin\zedc-cross.exe", "C:/runner/temp/zedpl/lib/zed/backends", r"C:\runner\temp\zedpl\lib\zed\backends"),
            ("install.ps1 Windows", r"C:\Users\luke\AppData\Local\Programs\zedpl\bin\zedc-cross.exe", "C:/Users/luke/AppData/Local/Programs/zedpl/lib/zed/backends", ""),
            ("Scoop Windows", r"C:\Users\luke\scoop\apps\zedpl\current\bin\zedc-cross.exe", "C:/Users/luke/scoop/apps/zedpl/current/lib/zed/backends", ""),
            ("Chocolatey Windows", r"C:\ProgramData\chocolatey\lib\zedpl\tools\zedpl-v0.9.1-x86_64-windows\bin\zedc-cross.exe", "C:/ProgramData/chocolatey/lib/zedpl/tools/zedpl-v0.9.1-x86_64-windows/lib/zed/backends", ""),
            ("WinGet Windows", r"C:\Users\luke\AppData\Local\Microsoft\WinGet\Packages\ZedPL.Zed\zedpl-v0.9.1-x86_64-windows\bin\zedc-cross.exe", "C:/Users/luke/AppData/Local/Microsoft/WinGet/Packages/ZedPL.Zed/zedpl-v0.9.1-x86_64-windows/lib/zed/backends", ""),
            ("npm Unix (@zedpl/cli-linux-x64)", "/usr/local/lib/node_modules/@zedpl/cli-linux-x64/bin/zedc-cross", "/usr/local/lib/node_modules/@zedpl/cli-linux-x64/lib/zed/backends", ""),
            ("npm Windows (@zedpl/cli-win32-x64)", r"C:\proj\node_modules\@zedpl\cli-win32-x64\bin\zedc-cross.exe", "C:/proj/node_modules/@zedpl/cli-win32-x64/lib/zed/backends", ""),
            ("PyPI wheel Unix (venv/bin)", "/home/luke/.venv/bin/zedc-cross", "/home/luke/.venv/lib/zed/backends", ""),
            ("PyPI wheel Windows (venv\\Scripts)", r"C:\Users\luke\.venv\Scripts\zedc-cross.exe", "C:/Users/luke/.venv/lib/zed/backends", ""),
        ]
        for label, exe_path, expected_dir, env_be in cases:
            cands = zedc_cross_collect_search_dirs(exe_path, env_backend_dir=env_be)
            self.assertIn(
                expected_dir,
                cands,
                f"{label}: expected {expected_dir!r} in zedc-cross search dirs {cands!r}",
            )
            for cand in cands:
                self.assertNotRegex(
                    cand.lower(),
                    r"(?:^|/)bin/lib(?:64)?(?:/|$)",
                    f"{label}: forbidden bin/lib candidate generated: {cand!r}",
                )

    def test_09_macos_hardened_runtime_jit_zero_xcode_arm64_x64_resign_and_tamper(self) -> None:
        # 9a. Validate packaging/macos/entitlements.plist strictly via plistlib
        ent_dict = plistlib.loads(ENTITLEMENTS_PLIST.read_bytes())
        for key in REQUIRED_MACOS_ENTITLEMENTS:
            self.assertIs(ent_dict.get(key), True, f"entitlements.plist must set {key}=<true/>")

        with tempfile.TemporaryDirectory(prefix="60v_macos_jit_") as td:
            tmp = Path(td)
            poison_path = build_poison_xcode_path(tmp)
            clean_env = {"PATH": str(poison_path), "LC_ALL": "C", "TZ": "UTC", "HOME": str(tmp), "TMPDIR": str(tmp)}

            # Test BOTH architectures (ARM64 + x86_64) AND BOTH zero-xcode signer entrypoints!
            matrix = [
                ("arm64_4bins_script", 0x0100000C, 0, "4bins"),
                ("x86_64_4bins_script", 0x01000007, 3, "4bins"),
                ("arm64_release_script", 0x0100000C, 0, "release"),
                ("x86_64_release_script", 0x01000007, 3, "release"),
            ]
            for label, cputype, cpusubtype, signer_kind in matrix:
                macho = tmp / f"zedi_{label}"
                build_minimal_macho64(macho, cputype=cputype, cpusubtype=cpusubtype, text_pages=3)

                if signer_kind == "4bins":
                    cmd = ["bash", str(BUILD_4BINS_SCRIPT), "--macos-signer", "pure-zed", "--sign-macho", str(macho)]
                else:
                    cmd = [
                        "bash", str(BUILD_RELEASE_SCRIPT), "sign-macos-jit",
                        str(macho), f"org.zedpl.{label}", str(ENTITLEMENTS_PLIST),
                    ]

                r_sign = run_cmd(cmd, cwd=REPO_ROOT, env=clean_env)
                self.assertEqual(r_sign.returncode, 0, f"{label} signing failed:\n{r_sign.stdout}\n{r_sign.stderr}")
                self.assertNotIn("POISON_XCODE_TOOL_INVOKED", r_sign.stderr)

                ok, errs = verify_macho64_hardened_jit_signature(macho)
                self.assertTrue(ok, f"{label} signature verification failed: {errs}")

                # Tamper a code byte in __text -> verification MUST FAIL!
                tampered = bytearray(macho.read_bytes())
                tampered[4096] ^= 0xFF
                macho.write_bytes(tampered)
                ok_tamp, errs_tamp = verify_macho64_hardened_jit_signature(macho)
                self.assertFalse(ok_tamp, f"{label}: tampered code byte must fail SHA-256 verification")
                self.assertTrue(any("code page" in e for e in errs_tamp), f"unexpected tamper errors: {errs_tamp}")

                # Idempotent re-sign on ALREADY-signed binary after modification -> MUST PASS again!
                r_resign = run_cmd(cmd, cwd=REPO_ROOT, env=clean_env)
                self.assertEqual(r_resign.returncode, 0, f"{label} re-sign failed: {r_resign.stderr}")
                self.assertNotIn("POISON_XCODE_TOOL_INVOKED", r_resign.stderr)
                ok_re, errs_re = verify_macho64_hardened_jit_signature(macho)
                self.assertTrue(ok_re, f"{label} re-signed verification failed: {errs_re}")

                # Tamper embedded entitlements XML -> special slot -5 SHA-256 MUST fail!
                raw_signed = bytearray(macho.read_bytes())
                idx_ent = raw_signed.find(b"com.apple.security.cs.allow-jit")
                self.assertGreater(idx_ent, 0, f"{label}: missing embedded allow-jit XML")
                raw_signed[idx_ent] ^= 0x20  # flip 'c' -> 'C'
                tamp_ent_path = tmp / f"tamp_ent_{label}"
                tamp_ent_path.write_bytes(raw_signed)
                ok_ent, errs_ent = verify_macho64_hardened_jit_signature(tamp_ent_path)
                self.assertFalse(ok_ent, f"{label}: tampered entitlements XML must fail verification")
                self.assertTrue(any("slot -5" in e or "allow-jit" in e for e in errs_ent), f"unexpected ent errors: {errs_ent}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
