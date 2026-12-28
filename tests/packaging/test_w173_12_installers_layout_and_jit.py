#!/usr/bin/env python3
"""w173_12 packaging audit tests for packaging/install.sh and packaging/install.ps1.

Verifies:
  1. Installs zedc, zedc-cross, zedi, zedsh + pure-Zed runtime + backend dynlibs in
     $(dirname "$ZED_INSTALL_DIR")/lib/zed/backends/ (NEVER bin/lib or bin/lib64),
     including trailing-slash and dot-segment path normalization.
  2. macOS ad-hoc Hardened Runtime JIT entitlements (LC_CODE_SIGNATURE + CS_ADHOC|CS_RUNTIME
     + CS_EXECSEG_JIT + special slot -5 + entitlements.plist) are preserved byte-for-byte
     on download/install with ZERO xcode-tools on PATH and atomic new-inode activation.
  3. SHA-256 verification is strictly fail-closed (mismatch, 404, missing entry, malformed
     digest, conflicting duplicate entries, missing hash tool all fail closed without
     mutating the active installation).
"""

from __future__ import annotations

import functools
import hashlib
import http.server
import os
import plistlib
import re
import shutil
import struct
import subprocess
import tarfile
import tempfile
import threading
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
INSTALL_SH = REPO_ROOT / "packaging" / "install.sh"
INSTALL_PS1 = REPO_ROOT / "packaging" / "install.ps1"
SITE_INSTALL_SH = REPO_ROOT / "docs" / "site" / "install.sh"
SITE_INSTALL_PS1 = REPO_ROOT / "docs" / "site" / "install.ps1"
ENTITLEMENTS_PLIST = REPO_ROOT / "packaging" / "macos" / "entitlements.plist"

BINS_4 = ("zedc", "zedc-cross", "zedi", "zedsh")
CANONICAL_BACKENDS = (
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
REQUIRED_ENTITLEMENT_KEYS = (
    "com.apple.security.cs.allow-jit",
    "com.apple.security.cs.allow-unsigned-executable-memory",
    "com.apple.security.cs.disable-library-validation",
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def detect_host_target() -> str:
    sys_name = os.uname().sysname
    mach = os.uname().machine
    os_tag = "linux" if sys_name == "Linux" else "macos" if sys_name == "Darwin" else sys_name.lower()
    arch_tag = "x86_64" if mach in ("x86_64", "amd64") else "aarch64" if mach in ("aarch64", "arm64") else mach
    return f"{arch_tag}-{os_tag}"


def align_up(v: int, a: int) -> int:
    return (v + a - 1) // a * a


def build_signed_macho64_with_jit_entitlements(xml_bytes: bytes, ident: str = "org.zedpl.zedi") -> bytes:
    """Build a minimal arm64 Mach-O 64 binary signed ad-hoc with Hardened Runtime + JIT entitlements."""
    ncmds = 3
    sizeofcmds = 72 + 72 + 16
    text_size = 4096
    le_fileoff = text_size
    cs_dataoff = le_fileoff

    raw = bytearray(text_size)
    struct.pack_into("<IIIIIIII", raw, 0, 0xFEEDFACF, 0x0100000C, 0, 2, ncmds, sizeofcmds, 0x00200085, 0)
    off = 32
    struct.pack_into("<II16sQQQQIIII", raw, off, 0x19, 72, b"__TEXT", 0x100000000, text_size, 0, text_size, 5, 5, 0, 0)
    off += 72
    le_lc_off = off
    struct.pack_into("<II16sQQQQIIII", raw, off, 0x19, 72, b"__LINKEDIT", 0x100004000, 16384, le_fileoff, 0, 1, 1, 0, 0)
    off += 72
    cs_lc_off = off
    struct.pack_into("<IIII", raw, off, 0x1D, 16, cs_dataoff, 0)

    raw[256:264] = struct.pack("<II", 0xD503201F, 0xD65F03C0)

    code_limit = cs_dataoff
    page_size = 4096
    n_code_slots = (code_limit + page_size - 1) // page_size
    n_special_slots = 5
    ident_bytes = ident.encode("utf-8") + b"\x00"
    ent_blob = struct.pack(">II", 0xFADE7171, 8 + len(xml_bytes)) + xml_bytes
    ent_hash = hashlib.sha256(ent_blob).digest()
    hash_off = 88 + len(ident_bytes) + 32 * n_special_slots
    cd_len = hash_off + 32 * n_code_slots
    sb_hdr = 28
    sb_len = sb_hdr + cd_len + len(ent_blob)
    sig_size = align_up(sb_len, 16)

    new_le_fsz = code_limit + sig_size - le_fileoff
    new_le_vsz = align_up(new_le_fsz, 16384)
    struct.pack_into("<I", raw, cs_lc_off + 12, sig_size)
    struct.pack_into("<Q", raw, le_lc_off + 48, new_le_fsz)
    struct.pack_into("<Q", raw, le_lc_off + 32, new_le_vsz)

    cs_flags = 0x00010002  # CS_ADHOC | CS_RUNTIME
    execseg_flags = 0x0051  # CS_EXECSEG_MAIN_BINARY | CS_EXECSEG_JIT | CS_EXECSEG_ALLOW_UNSIGNED

    sb = bytearray()
    sb += struct.pack(">III", 0xFADE0CC0, sb_len, 2)
    sb += struct.pack(">II", 0, sb_hdr)
    sb += struct.pack(">II", 5, sb_hdr + cd_len)
    sb += struct.pack(
        ">IIIIIIIIIBBBBIIIIQQQQ",
        0xFADE0C02,
        cd_len,
        0x00020400,
        cs_flags,
        hash_off,
        88,
        n_special_slots,
        n_code_slots,
        code_limit,
        32,
        2,
        0,
        12,
        0,
        0,
        0,
        0,
        0,
        0,
        text_size,
        execseg_flags,
    )
    sb += ident_bytes
    sb += ent_hash
    sb += b"\x00" * (32 * (n_special_slots - 1))
    for p in range(n_code_slots):
        start = p * page_size
        sb += hashlib.sha256(bytes(raw[start : min(start + page_size, code_limit)])).digest()
    sb += ent_blob
    if len(sb) < sig_size:
        sb += b"\x00" * (sig_size - len(sb))
    raw += sb
    return bytes(raw)


def verify_macho64_jit_signature(data: bytes) -> None:
    """Verify Mach-O 64 LC_CODE_SIGNATURE SuperBlob, CS_ADHOC|CS_RUNTIME, CS_EXECSEG_JIT, and slot -5."""
    if len(data) < 32 or struct.unpack_from("<I", data, 0)[0] != 0xFEEDFACF:
        raise AssertionError("not a 64-bit little-endian Mach-O binary")
    ncmds, _sizeofcmds = struct.unpack_from("<II", data, 16)
    off = 32
    cs_off = cs_sz = None
    for _ in range(ncmds):
        cmd, csz = struct.unpack_from("<II", data, off)
        if cmd == 0x1D:
            cs_off, cs_sz = struct.unpack_from("<II", data, off + 8)
            break
        off += csz
    if cs_off is None or cs_sz is None or cs_off + cs_sz > len(data):
        raise AssertionError("missing or truncated LC_CODE_SIGNATURE")
    sb = data[cs_off : cs_off + cs_sz]
    sb_magic, sb_len, count = struct.unpack_from(">III", sb, 0)
    if sb_magic != 0xFADE0CC0 or count < 2 or sb_len > cs_sz:
        raise AssertionError(f"invalid SuperBlob header: magic={sb_magic:#x} count={count}")

    cd_off = ent_off = None
    for i in range(count):
        slot_type, blob_off = struct.unpack_from(">II", sb, 12 + i * 8)
        if slot_type == 0:
            cd_off = blob_off
        elif slot_type == 5:
            ent_off = blob_off
    if cd_off is None or ent_off is None:
        raise AssertionError("SuperBlob missing CodeDirectory (slot 0) or Entitlements (slot 5)")

    (
        cd_magic,
        _cd_len,
        _version,
        cs_flags,
        hash_off,
        _ident_off,
        n_special,
        n_code,
        code_limit,
        hash_size,
        hash_type,
        _plat,
        page_shift,
    ) = struct.unpack_from(">IIIIIIIIIBBBB", sb, cd_off)
    if cd_magic != 0xFADE0C02:
        raise AssertionError(f"bad CodeDirectory magic: {cd_magic:#x}")
    if (cs_flags & 0x00010002) != 0x00010002:
        raise AssertionError(f"expected CS_ADHOC|CS_RUNTIME flags, got {cs_flags:#x}")
    if hash_size != 32 or hash_type != 2 or n_special < 5:
        raise AssertionError("unexpected CodeDirectory hash parameters")
    execseg_flags = struct.unpack_from(">Q", sb, cd_off + 80)[0]
    if (execseg_flags & 0x0010) == 0:
        raise AssertionError(f"missing CS_EXECSEG_JIT flag in execseg_flags={execseg_flags:#x}")

    ent_magic, ent_len = struct.unpack_from(">II", sb, ent_off)
    if ent_magic != 0xFADE7171:
        raise AssertionError(f"bad entitlements blob magic: {ent_magic:#x}")
    ent_blob = sb[ent_off : ent_off + ent_len]
    ent_xml = ent_blob[8:]
    parsed = plistlib.loads(ent_xml)
    for key in REQUIRED_ENTITLEMENT_KEYS:
        if parsed.get(key) is not True:
            raise AssertionError(f"embedded entitlements missing <true/> for {key}")

    slot_neg5_off = cd_off + hash_off - 5 * 32
    expected_ent_hash = sb[slot_neg5_off : slot_neg5_off + 32]
    if hashlib.sha256(ent_blob).digest() != expected_ent_hash:
        raise AssertionError("CodeDirectory special slot -5 SHA-256 mismatch")

    page_size = 1 << page_shift
    for p in range(n_code):
        start = p * page_size
        chunk = data[start : min(start + page_size, code_limit)]
        slot_off = cd_off + hash_off + p * 32
        if hashlib.sha256(chunk).digest() != sb[slot_off : slot_off + 32]:
            raise AssertionError(f"CodeDirectory page {p} SHA-256 mismatch")


def create_release_tar_xz(
    out_archive: Path,
    version: str,
    target: str,
    *,
    include_cross: bool = True,
    poison_bin_lib: str | None = None,
    dylib_ext: str = ".so",
    backend_payloads: dict[str, bytes] | None = None,
) -> Path:
    """Create a zedpl-<version>-<target>.tar.xz archive inside a temp staging dir."""
    root_name = f"zedpl-{version}-{target}"
    with tempfile.TemporaryDirectory() as stage_tmp:
        root = Path(stage_tmp) / root_name
        bin_dir = root / "bin"
        rt_dir = root / "lib" / "zed" / "rt"
        be_dir = root / "lib" / "zed" / "backends"
        bin_dir.mkdir(parents=True)
        rt_dir.mkdir(parents=True)
        be_dir.mkdir(parents=True)

        bins = BINS_4 if include_cross else ("zedc", "zedi", "zedsh")
        for b in bins:
            p = bin_dir / b
            p.write_text(f"#!/usr/bin/env sh\nprintf '%s %s\\n' '{b}' '{version}'\n", encoding="utf-8")
            p.chmod(0o755)

        (rt_dir / "libzed_rt_pure.a").write_bytes(b"!<arch>\n" + b"pure-rt-stub" * 4)
        (rt_dir / "zed_start.o").write_bytes(b"\x7fELF" + b"start-obj-stub" * 4)

        for stem in CANONICAL_BACKENDS:
            fname = f"{stem}{dylib_ext}"
            payload = (backend_payloads or {}).get(fname, f"ZABI_V1:{stem}:{target}\n".encode("utf-8"))
            bp = be_dir / fname
            bp.write_bytes(payload)
            bp.chmod(0o755)

        if poison_bin_lib is not None:
            bad = bin_dir / poison_bin_lib
            bad.mkdir(parents=True, exist_ok=True)
            (bad / "evil.so").write_bytes(b"poison")

        with tarfile.open(out_archive, "w:xz") as tf:
            tf.add(root, arcname=root_name)
    return out_archive


class QuietHandler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:
        return


class LocalHttpDir:
    def __init__(self, directory: Path) -> None:
        self.directory = directory
        handler = functools.partial(QuietHandler, directory=str(directory))
        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        self.port = self.server.server_address[1]
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    @property
    def base_url(self) -> str:
        return f"http://127.0.0.1:{self.port}"

    def __enter__(self) -> "LocalHttpDir":
        self.thread.start()
        return self

    def __exit__(self, *args: object) -> None:
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=5)


class TestW17312InstallersLayoutAndJit(unittest.TestCase):
    def test_01_byte_identical_mirrors_and_shell_syntax(self) -> None:
        self.assertEqual(
            INSTALL_SH.read_bytes(),
            SITE_INSTALL_SH.read_bytes(),
            "packaging/install.sh and docs/site/install.sh must be byte-identical",
        )
        self.assertEqual(
            INSTALL_PS1.read_bytes(),
            SITE_INSTALL_PS1.read_bytes(),
            "packaging/install.ps1 and docs/site/install.ps1 must be byte-identical",
        )
        for sh_bin in ("sh", "bash"):
            if shutil.which(sh_bin):
                res = subprocess.run([sh_bin, "-n", str(INSTALL_SH)], capture_output=True, text=True)
                self.assertEqual(res.returncode, 0, f"{sh_bin} -n failed: {res.stderr}")

    def test_02_install_sh_prefix_libdir_layout_never_bin_lib(self) -> None:
        version = "v0.9.1"
        target = detect_host_target()
        archive_name = f"zedpl-{version}-{target}.tar.xz"

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            srv_dir = tmp_path / "srv"
            srv_dir.mkdir()
            archive_path = create_release_tar_xz(srv_dir / archive_name, version, target)
            digest = sha256_file(archive_path)
            (srv_dir / "SHA256SUMS.txt").write_text(f"{digest}  {archive_name}\n", encoding="utf-8")

            with LocalHttpDir(srv_dir) as srv:
                cases = [
                    ("default_home", None, lambda h: h / ".local"),
                    ("explicit_bin", lambda h: str(h / "custom" / "bin"), lambda h: h / "custom"),
                    ("trailing_slashes", lambda h: f"{h / 'slashes' / 'bin'}///", lambda h: h / "slashes"),
                    ("dot_segment_slash", lambda h: f"{h / 'dotslash' / 'bin'}/./", lambda h: h / "dotslash"),
                    ("trailing_dot", lambda h: f"{h / 'dot' / 'bin'}/.", lambda h: h / "dot"),
                ]
                for name, install_dir_fn, expected_prefix_fn in cases:
                    with self.subTest(case=name):
                        home_dir = tmp_path / f"home_{name}"
                        home_dir.mkdir()
                        env = os.environ.copy()
                        env["HOME"] = str(home_dir)
                        env["ZED_VERSION"] = version
                        env["ZED_DOWNLOAD_BASE_URL"] = srv.base_url
                        env["ZED_REQUIRE_CROSS"] = "1"
                        env["ZED_REQUIRE_PURE_RT"] = "1"
                        env["ZED_REQUIRE_BACKENDS"] = "1"
                        env.pop("ZED_LIB_DIR", None)
                        if install_dir_fn is None:
                            env.pop("ZED_INSTALL_DIR", None)
                        else:
                            env["ZED_INSTALL_DIR"] = install_dir_fn(home_dir)

                        res = subprocess.run(
                            ["sh", str(INSTALL_SH)],
                            env=env,
                            capture_output=True,
                            text=True,
                        )
                        self.assertEqual(res.returncode, 0, f"{name} failed:\nSTDOUT:{res.stdout}\nSTDERR:{res.stderr}")

                        prefix = expected_prefix_fn(home_dir)
                        bin_dir = prefix / "bin"
                        rt_dir = prefix / "lib" / "zed" / "rt"
                        be_dir = prefix / "lib" / "zed" / "backends"

                        for b in BINS_4:
                            bp = bin_dir / b
                            self.assertTrue(bp.is_file(), f"{name}: missing {bp}")
                            self.assertTrue(os.access(bp, os.X_OK), f"{name}: not executable {bp}")

                        self.assertTrue((rt_dir / "libzed_rt_pure.a").is_file(), f"{name}: missing libzed_rt_pure.a")
                        self.assertTrue((rt_dir / "zed_start.o").is_file(), f"{name}: missing zed_start.o")
                        for stem in CANONICAL_BACKENDS:
                            self.assertTrue((be_dir / f"{stem}.so").is_file(), f"{name}: missing backend {stem}.so")

                        self.assertFalse((bin_dir / "lib").exists(), f"{name}: forbidden {bin_dir / 'lib'} created")
                        self.assertFalse((bin_dir / "lib64").exists(), f"{name}: forbidden {bin_dir / 'lib64'} created")

    def test_03_install_sh_rejects_forbidden_bin_lib_and_bin_lib64(self) -> None:
        version = "v0.9.1"
        target = detect_host_target()
        archive_name = f"zedpl-{version}-{target}.tar.xz"

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            good_srv = tmp_path / "srv_good"
            good_srv.mkdir()
            good_arch = create_release_tar_xz(good_srv / archive_name, version, target)
            (good_srv / "SHA256SUMS.txt").write_text(f"{sha256_file(good_arch)}  {archive_name}\n", encoding="utf-8")

            with LocalHttpDir(good_srv) as srv:
                bad_lib_dirs = [
                    "prefix/bin/lib/zed/backends",
                    "prefix/bin/lib64/zed/backends",
                    "prefix/bin/./lib/zed/backends",
                    "prefix/bin//lib64/zed/backends",
                ]
                for idx, rel in enumerate(bad_lib_dirs):
                    with self.subTest(bad_zed_lib_dir=rel):
                        home_dir = tmp_path / f"bad_lib_{idx}"
                        home_dir.mkdir()
                        env = os.environ.copy()
                        env["HOME"] = str(home_dir)
                        env["ZED_VERSION"] = version
                        env["ZED_DOWNLOAD_BASE_URL"] = srv.base_url
                        env["ZED_INSTALL_DIR"] = str(home_dir / "prefix" / "bin")
                        env["ZED_LIB_DIR"] = str(home_dir / rel)
                        res = subprocess.run(["sh", str(INSTALL_SH)], env=env, capture_output=True, text=True)
                        self.assertNotEqual(res.returncode, 0, f"expected refusal for ZED_LIB_DIR={rel}")
                        self.assertIn("forbidden bin/lib", res.stderr.lower())
                        self.assertFalse((home_dir / "prefix" / "bin" / "zedc").exists())

            for poison_dir in ("lib", "lib64"):
                with self.subTest(poison_archive=poison_dir):
                    bad_srv = tmp_path / f"srv_poison_{poison_dir}"
                    bad_srv.mkdir()
                    bad_arch = create_release_tar_xz(
                        bad_srv / archive_name, version, target, poison_bin_lib=poison_dir
                    )
                    (bad_srv / "SHA256SUMS.txt").write_text(
                        f"{sha256_file(bad_arch)}  {archive_name}\n", encoding="utf-8"
                    )
                    home_dir = tmp_path / f"home_poison_{poison_dir}"
                    home_dir.mkdir()
                    with LocalHttpDir(bad_srv) as srv:
                        env = os.environ.copy()
                        env["HOME"] = str(home_dir)
                        env["ZED_VERSION"] = version
                        env["ZED_DOWNLOAD_BASE_URL"] = srv.base_url
                        env["ZED_INSTALL_DIR"] = str(home_dir / "prefix" / "bin")
                        res = subprocess.run(["sh", str(INSTALL_SH)], env=env, capture_output=True, text=True)
                        self.assertNotEqual(res.returncode, 0, f"expected refusal for poisoned archive bin/{poison_dir}")
                        self.assertIn("forbidden bin/lib", res.stderr.lower())
                        self.assertFalse((home_dir / "prefix" / "bin" / "zedc").exists())

    def test_04_macos_adhoc_jit_entitlements_preserved_without_xcode_tools(self) -> None:
        self.assertTrue(ENTITLEMENTS_PLIST.is_file(), "packaging/macos/entitlements.plist must exist")
        plist_bytes = ENTITLEMENTS_PLIST.read_bytes()
        plist_data = plistlib.loads(plist_bytes)
        for key in REQUIRED_ENTITLEMENT_KEYS:
            self.assertIs(plist_data.get(key), True, f"entitlements.plist must enable {key}")

        sh_src = INSTALL_SH.read_text(encoding="utf-8")
        self.assertIsNone(
            re.search(r"\b(codesign|codesign_allocate|xcode-select|xcrun|clang|install_name_tool|lipo)\b", sh_src),
            "packaging/install.sh must never depend on or invoke xcode-tools",
        )
        sh_non_comment = "\n".join(
            line for line in sh_src.splitlines() if not line.lstrip().startswith("#")
        )
        self.assertIsNone(
            re.search(r"\binstall\b[^\n]*\s-s\b|\bstrip\b", sh_non_comment),
            "packaging/install.sh must never strip binaries (would destroy Mach-O LC_CODE_SIGNATURE)",
        )

        signed_macho = build_signed_macho64_with_jit_entitlements(plist_bytes, ident="org.zedpl.zedi")
        verify_macho64_jit_signature(signed_macho)
        signed_sha = sha256_bytes(signed_macho)

        version = "v0.9.1"
        mac_target = "aarch64-macos"
        archive_name = f"zedpl-{version}-{mac_target}.tar.xz"

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            srv_dir = tmp_path / "srv"
            srv_dir.mkdir()
            archive_path = create_release_tar_xz(
                srv_dir / archive_name,
                version,
                mac_target,
                dylib_ext=".dylib",
                backend_payloads={"libzed_be_arm64.dylib": signed_macho},
            )
            (srv_dir / "SHA256SUMS.txt").write_text(
                f"{sha256_file(archive_path)}  {archive_name}\n", encoding="utf-8"
            )

            shim_bin = tmp_path / "shim_bin"
            shim_bin.mkdir()
            xcode_hit = tmp_path / "xcode_tools_invoked.marker"

            fake_uname = shim_bin / "uname"
            fake_uname.write_text(
                "#!/usr/bin/env sh\n"
                'if [ "$1" = "-s" ]; then printf "Darwin\\n"; exit 0; fi\n'
                'if [ "$1" = "-m" ]; then printf "arm64\\n"; exit 0; fi\n'
                'printf "Darwin\\n"\n',
                encoding="utf-8",
            )
            fake_uname.chmod(0o755)

            for tool in ("codesign", "codesign_allocate", "xcode-select", "xcrun", "clang", "strip", "install_name_tool"):
                p = shim_bin / tool
                p.write_text(
                    f"#!/usr/bin/env sh\necho '{tool}' >> '{xcode_hit}'\nexit 99\n",
                    encoding="utf-8",
                )
                p.chmod(0o755)

            home_dir = tmp_path / "mac_home"
            home_dir.mkdir()
            install_dir = home_dir / "prefix" / "bin"
            install_dir.mkdir(parents=True)
            old_zedc = install_dir / "zedc"
            old_zedc.write_text("#!/usr/bin/env sh\necho old\n", encoding="utf-8")
            old_zedc.chmod(0o755)
            old_inode = old_zedc.stat().st_ino

            with LocalHttpDir(srv_dir) as srv:
                env = os.environ.copy()
                env["HOME"] = str(home_dir)
                env["PATH"] = f"{shim_bin}:{env.get('PATH', '')}"
                env["ZED_VERSION"] = version
                env["ZED_DOWNLOAD_BASE_URL"] = srv.base_url
                env["ZED_INSTALL_DIR"] = str(install_dir)
                env["ZED_REQUIRE_CROSS"] = "1"
                env["ZED_REQUIRE_BACKENDS"] = "1"

                res = subprocess.run(["sh", str(INSTALL_SH)], env=env, capture_output=True, text=True)
                self.assertEqual(res.returncode, 0, f"macOS install.sh failed:\n{res.stderr}")
                self.assertFalse(xcode_hit.exists(), "install.sh invoked xcode-tools during macOS install!")

                new_inode = (install_dir / "zedc").stat().st_ino
                self.assertNotEqual(old_inode, new_inode, "install.sh must replace binaries via new inode (mv -f)")

                installed_macho = home_dir / "prefix" / "lib" / "zed" / "backends" / "libzed_be_arm64.dylib"
                self.assertTrue(installed_macho.is_file())
                installed_bytes = installed_macho.read_bytes()
                self.assertEqual(sha256_bytes(installed_bytes), signed_sha)
                verify_macho64_jit_signature(installed_bytes)

                staged_bin = tmp_path / "staged_zedi"
                final_bin = tmp_path / "final_zedi"
                r_inst = subprocess.run(
                    ["install", "-m", "0755", str(installed_macho), str(staged_bin)],
                    env=env,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(r_inst.returncode, 0, r_inst.stderr)
                os.replace(staged_bin, final_bin)
                self.assertEqual(sha256_file(final_bin), signed_sha)
                verify_macho64_jit_signature(final_bin.read_bytes())

    def test_05_install_sh_sha256_fail_closed(self) -> None:
        version = "v0.9.1"
        target = detect_host_target()
        archive_name = f"zedpl-{version}-{target}.tar.xz"

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            good_arch = create_release_tar_xz(tmp_path / f"good_{archive_name}", version, target)
            good_sha = sha256_file(good_arch)
            wrong_sha = ("0" if good_sha[0] != "0" else "1") + good_sha[1:]

            fail_cases = [
                ("mismatch", f"{wrong_sha}  {archive_name}\n", "mismatch"),
                ("missing_sums_404", None, "failed to download"),
                ("missing_entry", f"{good_sha}  other-archive.tar.xz\n", "not found"),
                ("malformed_short_hex", f"deadbeef  {archive_name}\n", "malformed"),
                ("extra_field", f"{good_sha}  {archive_name}  extra\n", "not found"),
                (
                    "conflicting_duplicates",
                    f"{good_sha}  {archive_name}\n{wrong_sha}  {archive_name}\n",
                    "conflicting",
                ),
            ]
            for name, sums_content, err_substr in fail_cases:
                with self.subTest(sha_case=name):
                    srv_dir = tmp_path / f"srv_{name}"
                    srv_dir.mkdir()
                    shutil.copy2(good_arch, srv_dir / archive_name)
                    if sums_content is not None:
                        (srv_dir / "SHA256SUMS.txt").write_text(sums_content, encoding="utf-8")

                    home_dir = tmp_path / f"home_{name}"
                    bin_dir = home_dir / "prefix" / "bin"
                    bin_dir.mkdir(parents=True)
                    sentinel = bin_dir / "zedc"
                    sentinel.write_text("#!/usr/bin/env sh\necho sentinel-v0\n", encoding="utf-8")
                    sentinel.chmod(0o755)

                    with LocalHttpDir(srv_dir) as srv:
                        env = os.environ.copy()
                        env["HOME"] = str(home_dir)
                        env["ZED_VERSION"] = version
                        env["ZED_DOWNLOAD_BASE_URL"] = srv.base_url
                        env["ZED_INSTALL_DIR"] = str(bin_dir)
                        res = subprocess.run(["sh", str(INSTALL_SH)], env=env, capture_output=True, text=True)
                        self.assertNotEqual(res.returncode, 0, f"{name}: must fail closed")
                        self.assertIn(err_substr, res.stderr.lower(), f"{name}: stderr={res.stderr}")
                        self.assertIn("sentinel-v0", sentinel.read_text(encoding="utf-8"))

            with self.subTest(sha_case="uppercase_crlf_ok"):
                srv_dir = tmp_path / "srv_upper_crlf"
                srv_dir.mkdir()
                shutil.copy2(good_arch, srv_dir / archive_name)
                (srv_dir / "SHA256SUMS.txt").write_bytes(f"{good_sha.upper()} *{archive_name}\r\n".encode("utf-8"))
                home_dir = tmp_path / "home_upper_crlf"
                home_dir.mkdir()
                with LocalHttpDir(srv_dir) as srv:
                    env = os.environ.copy()
                    env["HOME"] = str(home_dir)
                    env["ZED_VERSION"] = version
                    env["ZED_DOWNLOAD_BASE_URL"] = srv.base_url
                    env["ZED_INSTALL_DIR"] = str(home_dir / "prefix" / "bin")
                    res = subprocess.run(["sh", str(INSTALL_SH)], env=env, capture_output=True, text=True)
                    self.assertEqual(res.returncode, 0, f"uppercase CRLF failed:\n{res.stderr}")

            with self.subTest(sha_case="missing_hash_tools"):
                srv_dir = tmp_path / "srv_nohash"
                srv_dir.mkdir()
                shutil.copy2(good_arch, srv_dir / archive_name)
                (srv_dir / "SHA256SUMS.txt").write_text(f"{good_sha}  {archive_name}\n", encoding="utf-8")

                min_bin = tmp_path / "min_bin"
                min_bin.mkdir()
                for cmd in ("sh", "curl", "tar", "xz", "uname", "mktemp", "awk", "sed", "tr", "rm", "mkdir"):
                    found = shutil.which(cmd)
                    if found:
                        os.symlink(found, min_bin / cmd)

                home_dir = tmp_path / "home_nohash"
                home_dir.mkdir()
                with LocalHttpDir(srv_dir) as srv:
                    env = {
                        "HOME": str(home_dir),
                        "PATH": str(min_bin),
                        "ZED_VERSION": version,
                        "ZED_DOWNLOAD_BASE_URL": srv.base_url,
                        "ZED_INSTALL_DIR": str(home_dir / "prefix" / "bin"),
                    }
                    res = subprocess.run(
                        [str(min_bin / "sh"), str(INSTALL_SH)],
                        env=env,
                        capture_output=True,
                        text=True,
                    )
                    self.assertNotEqual(res.returncode, 0, "must fail closed without sha256sum/shasum")
                    self.assertIn("neither sha256sum nor shasum", res.stderr.lower())

    def test_06_install_ps1_layout_no_bin_lib_and_sha256_fail_closed(self) -> None:
        ps1 = INSTALL_PS1.read_text(encoding="utf-8")

        for token in (
            '"zedc.exe", "zedc-cross.exe", "zedi.exe", "zedsh.exe"',
            'lib\\zed\\rt\\libzed_rt_pure.a',
            'lib\\zed\\rt\\zed_start.o',
            'Join-Path $PrefixDir "lib\\zed\\backends"',
            '$PrefixDir = Split-Path -Path $TrimmedInstallDir -Parent',
            '$TrimmedInstallDir = Normalize-PathEntry $InstallDir',
            'Normalize-PathEntry $env:ZED_LIB_DIR',
        ):
            self.assertIn(token, ps1, f"install.ps1 missing required layout contract: {token}")

        self.assertIn("$Cleaned.Contains('\\.\\')", ps1)
        self.assertIn("$Cleaned.EndsWith('\\.')", ps1)
        self.assertIn('Join-Path $SrcBinDir "lib64"', ps1)
        self.assertIn(r"(?i)(^|\\)bin\\lib(64)?(\\|$)", ps1)

        self.assertIn("Conflicting SHA-256 entries", ps1)
        self.assertIn("if ($Actual -notmatch '^[0-9a-f]{64}$')", ps1)
        self.assertIn("if ($Actual -ne $Expected)", ps1)
        self.assertNotRegex(ps1, r"(?i)SKIP_CHECKSUM|NO_VERIFY|IGNORE_SHA")


if __name__ == "__main__":
    unittest.main(verbosity=2)
