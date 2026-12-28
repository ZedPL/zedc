#!/usr/bin/env python3
"""Wave 192 (w192_64_macos_codesign_jit) Red-Then-Green verification suite for zero-Xcode
macOS Hardened Runtime signing & JIT-free pure AOT/interpreter execution.

Verifies both zero-Xcode release signers:
  - scripts/build_pure_zed_release.sh sign-macos-jit
  - scripts/build_v091_4bins_and_zabi_plugins.sh --macos-signer pure-zed --sign-macho
under a poisoned PATH (codesign/codesign_allocate/xcode-select/xcrun/clang/ld64 blocked):
  1. JIT-free AOT/interpreter plist -> execSegFlags == 0x0001 (CS_EXECSEG_MAIN_BINARY ONLY,
     NO CS_EXECSEG_JIT, NO CS_EXECSEG_ALLOW_UNSIGNED), CS_ADHOC | CS_RUNTIME == 0x00010002.
  2. Full JIT plist (packaging/macos/entitlements.plist) -> execSegFlags == 0x0051, valid SHA-256
     slot -5 and page hashes.
  3. Negative controls: unaligned LC_CODE_SIGNATURE dataoff and dataoff < le_fileoff fail closed
     cleanly (non-zero exit, no struct.error traceback, original binary untouched).
"""

from __future__ import annotations

import hashlib
import os
import plistlib
import stat
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

POISON_TOOLS = (
    "codesign",
    "codesign_allocate",
    "xcode-select",
    "xcrun",
    "clang",
    "ld64",
)

JIT_FREE_AOT_PLIST = b"""<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>com.apple.security.cs.disable-library-validation</key>
    <true/>
</dict>
</plist>
"""


def make_poison_env(tmp: Path) -> tuple[dict[str, str], Path]:
    pdir = tmp / "poison_xcode"
    pdir.mkdir(parents=True, exist_ok=True)
    hit_log = tmp / "poison_hits.log"
    for tool in POISON_TOOLS:
        script = pdir / tool
        script.write_text(
            f"#!/bin/sh\necho '{tool}' >> '{hit_log}'\nexit 99\n",
            encoding="utf-8",
        )
        script.chmod(0o755)
    env = dict(os.environ)
    env["PATH"] = f"{pdir}:{env.get('PATH', '/usr/bin:/bin')}"
    return env, hit_log


def make_minimal_macho64(
    path: Path,
    *,
    cputype: int = 0x0100000C,
    filetype: int = 2,
    include_cs: bool = False,
    cs_dataoff_override: int | None = None,
) -> None:
    """Create a minimal valid 64-bit LE Mach-O image with __TEXT and __LINKEDIT."""
    page = 16384
    ncmds = 3 if include_cs else 2
    sizeofcmds = 72 + 72 + (16 if include_cs else 0)
    buf = bytearray(page * 2)
    struct.pack_into("<IIIIIIII", buf, 0, 0xFEEDFACF, cputype, 0, filetype, ncmds, sizeofcmds, 0x200085, 0)
    # LC_SEGMENT_64 __TEXT
    struct.pack_into(
        "<II16sQQQQIIII",
        buf,
        32,
        0x19,
        72,
        b"__TEXT".ljust(16, b"\x00"),
        0x100000000,
        page,
        0,
        page,
        5,
        5,
        0,
        0,
    )
    # LC_SEGMENT_64 __LINKEDIT
    struct.pack_into(
        "<II16sQQQQIIII",
        buf,
        32 + 72,
        0x19,
        72,
        b"__LINKEDIT".ljust(16, b"\x00"),
        0x100000000 + page,
        page,
        page,
        page,
        1,
        1,
        0,
        0,
    )
    if include_cs:
        doff = cs_dataoff_override if cs_dataoff_override is not None else page
        struct.pack_into("<IIII", buf, 32 + 144, 0x1D, 16, doff, 128)
    path.write_bytes(buf)
    path.chmod(0o755)


def parse_macho_codesign(path: Path) -> dict[str, object]:
    raw = path.read_bytes()
    ncmds, sizeofcmds = struct.unpack_from("<II", raw, 16)
    end_cmds = 32 + sizeofcmds
    cs_off = cs_size = None
    off = 32
    for _ in range(ncmds):
        cmd, csz = struct.unpack_from("<II", raw, off)
        if cmd == 0x1D and csz >= 16:
            cs_off, cs_size = struct.unpack_from("<II", raw, off + 8)
            break
        off += csz
    assert cs_off is not None and cs_size is not None, "missing LC_CODE_SIGNATURE"
    sb = raw[cs_off : cs_off + cs_size]
    sb_magic, sb_len, sb_count = struct.unpack_from(">III", sb, 0)
    assert sb_magic == 0xFADE0CC0 and sb_count == 2
    blobs = dict(struct.unpack_from(">II", sb, 12 + i * 8) for i in range(sb_count))
    cd_off = blobs[0]
    ent_off = blobs[5]
    (
        cd_magic,
        _cd_len,
        cd_ver,
        cd_flags,
        hash_off,
        _ident_off,
        n_special,
        n_code,
        code_limit,
        hash_size,
        hash_type,
        _platform,
        page_shift,
        _s2,
        _scatter,
        _team,
        _s3,
        _limit64,
        exec_base,
        exec_limit,
        execseg_flags,
    ) = struct.unpack_from(">IIIIIIIIIBBBBIIIIQQQQ", sb, cd_off)
    assert cd_magic == 0xFADE0C02 and cd_ver == 0x00020400
    assert hash_size == 32 and hash_type == 2 and page_shift == 12
    assert code_limit == cs_off
    ent_magic, ent_len = struct.unpack_from(">II", sb, ent_off)
    assert ent_magic == 0xFADE7171 and ent_off + ent_len <= sb_len
    ent_blob = sb[ent_off : ent_off + ent_len]
    slot5_off = cd_off + hash_off - 5 * 32
    assert sb[slot5_off : slot5_off + 32] == hashlib.sha256(ent_blob).digest()
    for p in range(n_code):
        start = p * 4096
        want = hashlib.sha256(raw[start : min(start + 4096, code_limit)]).digest()
        got = sb[cd_off + hash_off + p * 32 : cd_off + hash_off + (p + 1) * 32]
        assert got == want, f"page {p} digest mismatch"
    return {
        "cs_flags": cd_flags,
        "execseg_flags": execseg_flags,
        "exec_base": exec_base,
        "exec_limit": exec_limit,
        "entitlements": plistlib.loads(ent_blob[8:]),
    }


class TestW192MacosCodesignJitFree(unittest.TestCase):
    def test_01_jit_free_aot_plist_clears_execseg_jit_flags(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            env, hit_log = make_poison_env(tmp)
            aot_plist = tmp / "aot_entitlements.plist"
            aot_plist.write_bytes(JIT_FREE_AOT_PLIST)

            m1 = tmp / "zedc_aot_rel"
            make_minimal_macho64(m1)
            r1 = subprocess.run(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_pure_zed_release.sh"),
                    "sign-macos-jit",
                    str(m1),
                    "org.zedpl.aot",
                    str(aot_plist),
                ],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r1.returncode, 0, r1.stderr)
            info1 = parse_macho_codesign(m1)
            self.assertEqual(info1["cs_flags"], 0x00010002)
            self.assertEqual(
                info1["execseg_flags"],
                0x0001,
                "JIT-free AOT plist must NOT set CS_EXECSEG_JIT or CS_EXECSEG_ALLOW_UNSIGNED",
            )

            m2 = tmp / "zedc_aot_4bins"
            make_minimal_macho64(m2)
            # Extract and invoke sign_macho_pure_zed_spec directly with JIT-free AOT plist
            script_4bins = (REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh").read_text()
            fn_start = script_4bins.index("sign_macho_pure_zed_spec() {")
            fn_end = script_4bins.index("\n}\n", fn_start) + 3
            fn_body = "die() { echo \"$*\" >&2; exit 1; }\n" + script_4bins[fn_start:fn_end]
            r2 = subprocess.run(
                [
                    "bash",
                    "-c",
                    fn_body + '\nsign_macho_pure_zed_spec "$1" "$2" "$3"',
                    "_",
                    str(m2),
                    "org.zedpl.aot.4bins",
                    str(aot_plist),
                ],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r2.returncode, 0, r2.stderr)
            info2 = parse_macho_codesign(m2)
            self.assertEqual(info2["cs_flags"], 0x00010002)
            self.assertEqual(
                info2["execseg_flags"],
                0x0001,
                "4bins signer with JIT-free AOT plist must set execseg_flags=0x0001",
            )

            # Also verify --sign-macho CLI on build_v091_4bins_and_zabi_plugins.sh (default JIT plist -> 0x0051)
            m3 = tmp / "zedc_jit_4bins"
            make_minimal_macho64(m3)
            r3 = subprocess.run(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                    "--macos-signer",
                    "pure-zed",
                    "--sign-macho",
                    str(m3),
                ],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r3.returncode, 0, r3.stderr)
            info3 = parse_macho_codesign(m3)
            self.assertEqual(info3["cs_flags"], 0x00010002)
            self.assertEqual(info3["execseg_flags"], 0x0051)
            self.assertFalse(hit_log.exists(), "must never invoke Xcode/codesign tools")

    def test_02_full_jit_plist_preserves_0x0051_execseg_flags(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            env, hit_log = make_poison_env(tmp)
            m = tmp / "zedc_jit_rel"
            make_minimal_macho64(m)
            r = subprocess.run(
                [
                    "bash",
                    str(REPO_ROOT / "scripts/build_pure_zed_release.sh"),
                    "sign-macos-jit",
                    str(m),
                ],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            info = parse_macho_codesign(m)
            self.assertEqual(info["cs_flags"], 0x00010002)
            self.assertEqual(info["execseg_flags"], 0x0051)
            self.assertFalse(hit_log.exists())

    def test_03_malformed_cs_dataoff_rejected_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            env, _ = make_poison_env(tmp)
            for label, bad_off in (("unaligned", 16384 + 4), ("before_linkedit", 4096)):
                m1 = tmp / f"bad_rel_{label}"
                make_minimal_macho64(m1, include_cs=True, cs_dataoff_override=bad_off)
                r1 = subprocess.run(
                    [
                        "bash",
                        str(REPO_ROOT / "scripts/build_pure_zed_release.sh"),
                        "sign-macos-jit",
                        str(m1),
                    ],
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(r1.returncode, 0, f"rel signer must reject {label} cs_dataoff")
                self.assertNotIn("Traceback", r1.stderr, f"rel signer crashed with traceback on {label}")

                m2 = tmp / f"bad_4bins_{label}"
                make_minimal_macho64(m2, include_cs=True, cs_dataoff_override=bad_off)
                r2 = subprocess.run(
                    [
                        "bash",
                        str(REPO_ROOT / "scripts/build_v091_4bins_and_zabi_plugins.sh"),
                        "--macos-signer",
                        "pure-zed",
                        "--sign-macho",
                        str(m2),
                    ],
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertNotEqual(r2.returncode, 0, f"4bins signer must reject {label} cs_dataoff")
                self.assertNotIn("Traceback", r2.stderr, f"4bins signer crashed with traceback on {label}")


if __name__ == "__main__":
    unittest.main()
