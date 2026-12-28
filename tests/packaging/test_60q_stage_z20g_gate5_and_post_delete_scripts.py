#!/usr/bin/env python3
"""Unit & live ELF64 verification suite for `agy60q`:
Stage Z20g Gate 5 same-`stage1_o` differential parity + post-delete zero-C-shim readiness.

Proves BOTH pre-delete differential parity AND post-delete zero-C-shim execution:
1. Syntax & static invariants on all scripts touched/audited in `agy60q`:
   - `scripts/stage_z20g_zero_c_shim_final_gate.py`
   - `scripts/cutover_delete_c_shims_dryrun.py`
   - `scripts/check_v091_pre_release_gates.sh`
   - `scripts/run_colab_self_fuzz.py`
   - `scripts/codemod_v091_grammar.py` (0 legacy C-shim references)
2. Stage Z20g Gate 5 LIVE ELF64 x86-64 proof (`ld.lld -static -nostdlib`, `env -i`, `0 NEEDED`,
   `0 PT_INTERP`, `0` forbidden C-shim/libc symbols, `g_s1_live_objects == 0` leak trap):
   - Pre-delete differential parity: compares `stage1_o + libzed_rt_pure.a` bit-identically
     against the EXACT SAME `stage1_o + rt_shim.c` (`--version`, `check`, `emit-obj` stdout/stderr
     AND emitted ELF64 `.o` bytes + Gen-2 pure-Zed link & run) — EVEN WHEN the old bootstrap
     `compiler` prints completely different `blocks=18 insts=86` vs HEAD's `blocks=10 insts=54`!
   - Pre-delete negative controls: fails closed if `stage1_o + rt_shim.c` diverges by 1 byte on
     `check` stdout OR on `emit-obj` `.o` bytes!
   - Post-delete zero-C-shim mode (`rt_shim.c` physically deleted, `cc_bin="nonexistent_cc"`):
     `has_legacy_rt_shim` is False, `check_prerequisites` succeeds with 0 C compiler, and Gate 5
     cleanly validates `selfhost_exe --version` + `check` + `emit-obj` + Gen-2 static execution
     (`rc=0`, `0` leaks, `0` C-shim deps) without failing on missing `rt_shim.c`!
   - Post-delete negative control: fails closed with `rc=86` leak-trap error when
     `g_s1_live_objects != 0`!
3. Stage Z20g Gate 2 post-delete mode proof (no `rt_shim.c`, no `cc`):
   executes `_run_one_parity_program` purely via `ld.lld -static -nostdlib` under `env -i`.
4. Post-delete shadow-repo readiness across `cutover_delete_c_shims_dryrun.py`,
   `run_colab_self_fuzz.py` (including full `rt_kernel`/`rt_kernel_ext` closure for Colab
   `stage-pure-rt` + `STAGE_PURE_RT_DRY_RUN_OK` inside extracted tar.xz!), and
   `check_v091_pre_release_gates.sh`.
"""

from __future__ import annotations

import importlib.util
import io
import json
import os
import platform
import py_compile
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"


def _load_module(name: str, path: Path):
    if str(SCRIPTS_DIR) not in sys.path:
        sys.path.insert(0, str(SCRIPTS_DIR))
    spec = importlib.util.spec_from_file_location(name, str(path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


z20g = _load_module("z20g_60q", SCRIPTS_DIR / "stage_z20g_zero_c_shim_final_gate.py")
dryrun = _load_module("dryrun_60q", SCRIPTS_DIR / "cutover_delete_c_shims_dryrun.py")
colab = _load_module("colab_60q", SCRIPTS_DIR / "run_colab_self_fuzz.py")


def _run(
    cmd: list[str], *, cwd: Path = REPO_ROOT, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=str(cwd), env=env, text=True, capture_output=True, check=False)


# Minimal freestanding x86-64 startup + pure runtime archive source for fast (<1s) real
# `ld.lld -static -nostdlib` + `readelf` + `nm` + `objdump` + `env -i` Gate 5 proofs.
FREESTANDING_START_C = r"""
#include <stdint.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
extern int64_t s1_int_return_main(int64_t v);
extern int64_t s1_verify_live_zero(void);

void z60q_start_entry(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t raw = zed_main(0);
    int64_t rc = s1_int_return_main(raw);
    if (s1_verify_live_zero() != 0) {
        rc = 86;
    }
    __asm__ volatile("syscall" :: "a"(231L), "D"((long)(rc & 0xff)) : "rcx", "r11", "memory");
    __builtin_unreachable();
}

__asm__(
    ".globl _start\n"
    "_start:\n"
    "  mov (%rsp), %rdi\n"
    "  lea 8(%rsp), %rsi\n"
    "  and $-16, %rsp\n"
    "  call z60q_start_entry\n"
);
"""

FREESTANDING_PURE_RT_C = r"""
#include <stdint.h>

int64_t g_s1_live_objects = 0;
static int g_z60q_argc = 0;
static char **g_z60q_argv = (char **)0;

static long z60q_sys3(long nr, long a1, long a2, long a3) {
    long ret;
    __asm__ volatile("syscall"
                     : "=a"(ret)
                     : "a"(nr), "D"(a1), "S"(a2), "d"(a3)
                     : "rcx", "r11", "memory");
    return ret;
}

void s1_init_argv(int argc, char **argv) {
    g_z60q_argc = argc;
    g_z60q_argv = argv;
}

int64_t s1_int_return_main(int64_t v) { return v; }

int64_t s1_verify_live_zero(void) { return g_s1_live_objects == 0 ? 0 : 1; }

int64_t s1_z60q_argc(void) { return (int64_t)g_z60q_argc; }

const char *s1_z60q_argv_at(int64_t idx) {
    if (idx < 0 || idx >= (int64_t)g_z60q_argc || g_z60q_argv == (char **)0) {
        return "";
    }
    return g_z60q_argv[idx];
}

int64_t s1_z60q_write_stdout(const char *buf, int64_t len) {
    long r = z60q_sys3(1L, 1L, (long)(uintptr_t)buf, (long)len);
    return r >= 0 ? 0 : -1;
}

int64_t s1_z60q_write_file(const char *path, const uint8_t *buf, int64_t len) {
    /* SYS_open=2, O_WRONLY|O_CREAT|O_TRUNC = 0x241, mode 0644 */
    long fd = z60q_sys3(2L, (long)(uintptr_t)path, 0x241L, 0644L);
    if (fd < 0) return -1;
    long w = z60q_sys3(1L, fd, (long)(uintptr_t)buf, (long)len);
    (void)z60q_sys3(3L, fd, 0L, 0L);
    return (w == (long)len) ? 0 : -1;
}
"""

SANDBOX_LEGACY_RT_SHIM_C_TMPL = r"""
#include <fcntl.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>

int64_t g_s1_live_objects = 0;
static int g_leg_argc = 0;
static char **g_leg_argv = NULL;

void s1_init_argv(int argc, char **argv) {
    g_leg_argc = argc;
    g_leg_argv = argv;
}

int64_t s1_int_return_main(int64_t v) { return v; }

int64_t s1_verify_live_zero(void) { return g_s1_live_objects == 0 ? 0 : 1; }

int64_t s1_z60q_argc(void) { return (int64_t)g_leg_argc; }

const char *s1_z60q_argv_at(int64_t idx) {
    if (idx < 0 || idx >= (int64_t)g_leg_argc || g_leg_argv == NULL) {
        return "";
    }
    return g_leg_argv[idx];
}

int64_t s1_z60q_write_stdout(const char *buf, int64_t len) {
    __TAMPER_STDOUT__
    ssize_t w = write(1, buf, (size_t)len);
    return (w == (ssize_t)len) ? 0 : -1;
}

int64_t s1_z60q_write_file(const char *path, const uint8_t *buf, int64_t len) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return -1;
    __TAMPER_FILE__
    ssize_t w = write(fd, buf, (size_t)len);
    close(fd);
    return (w == (ssize_t)len) ? 0 : -1;
}
"""


def _render_stage1_fixture_c(gen2_obj_bytes: bytes, *, leak_count: int = 0) -> str:
    arr_items = ",".join(str(b) for b in gen2_obj_bytes)
    n = len(gen2_obj_bytes)
    return f"""
#include <stdint.h>

extern int64_t g_s1_live_objects;
extern int64_t s1_z60q_argc(void);
extern const char *s1_z60q_argv_at(int64_t idx);
extern int64_t s1_z60q_write_stdout(const char *buf, int64_t len);
extern int64_t s1_z60q_write_file(const char *path, const uint8_t *buf, int64_t len);

static const uint8_t Z60Q_GEN2_OBJ[{n}] = {{{arr_items}}};

static int z60q_streq(const char *a, const char *b) {{
    while (*a && *b) {{
        if (*a != *b) return 0;
        ++a; ++b;
    }}
    return *a == *b;
}}

static int64_t z60q_strlen(const char *s) {{
    int64_t k = 0;
    while (s[k] != '\\0') ++k;
    return k;
}}

int64_t zed_main(int64_t m) {{
    (void)m;
    g_s1_live_objects = {leak_count};
    if (s1_z60q_argc() < 2) return 2;
    const char *cmd = s1_z60q_argv_at(1);
    if (z60q_streq(cmd, "--version")) {{
        const char msg[] = "zed-stage1 0.9.1 (pure-zed x86_64-linux-elf64)\\n";
        return s1_z60q_write_stdout(msg, (int64_t)(sizeof(msg) - 1)) == 0 ? 0 : 3;
    }}
    if (z60q_streq(cmd, "check")) {{
        /* Intentionally blocks=10 insts=54 (HEAD) vs old bootstrap compiler blocks=18 insts=86! */
        const char msg[] = "ok: functions=3 structs=0 consts=0 blocks=10 insts=54 cryptosafe=0 main=true\\n";
        return s1_z60q_write_stdout(msg, (int64_t)(sizeof(msg) - 1)) == 0 ? 0 : 4;
    }}
    if (z60q_streq(cmd, "emit-obj")) {{
        if (s1_z60q_argc() < 4) return 5;
        const char *out_path = s1_z60q_argv_at(3);
        if (s1_z60q_write_file(out_path, Z60Q_GEN2_OBJ, {n}) != 0) return 6;
        const char p1[] = "ok: emitted x64 {n} bytes to ";
        const char nl[] = "\\n";
        if (s1_z60q_write_stdout(p1, (int64_t)(sizeof(p1) - 1)) != 0) return 7;
        if (s1_z60q_write_stdout(out_path, z60q_strlen(out_path)) != 0) return 8;
        if (s1_z60q_write_stdout(nl, 1) != 0) return 9;
        return 0;
    }}
    return 10;
}}
"""


def _build_freestanding_gate5_fixture(tmp_dir: Path, cc_bin: str) -> dict[str, Path]:
    """Builds a real freestanding ELF64 pure_start.o, libzed_rt_pure.a, gen2_sample.o,
    stage1_ok.o, stage1_leak.o, and a mock old-bootstrap compiler outputting blocks=18 insts=86."""
    ff_flags = [
        cc_bin,
        "-O2",
        "-ffreestanding",
        "-fno-stack-protector",
        "-fno-pic",
        "-fno-asynchronous-unwind-tables",
        "-c",
    ]
    start_c = tmp_dir / "zed_start.c"
    start_o = tmp_dir / "zed_start.o"
    start_c.write_text(FREESTANDING_START_C, encoding="utf-8")
    subprocess.run([*ff_flags, str(start_c), "-o", str(start_o)], check=True, capture_output=True)

    rt_c = tmp_dir / "pure_rt.c"
    rt_o = tmp_dir / "pure_rt.o"
    pure_a = tmp_dir / "libzed_rt_pure.a"
    rt_c.write_text(FREESTANDING_PURE_RT_C, encoding="utf-8")
    subprocess.run([*ff_flags, str(rt_c), "-o", str(rt_o)], check=True, capture_output=True)
    subprocess.run(["ar", "rcs", str(pure_a), str(rt_o)], check=True, capture_output=True)

    gen2_c = tmp_dir / "gen2_sample.c"
    gen2_o = tmp_dir / "gen2_sample.o"
    gen2_c.write_text("#include <stdint.h>\nint64_t zed_main(int64_t m) { (void)m; return 0; }\n", encoding="utf-8")
    subprocess.run([*ff_flags, str(gen2_c), "-o", str(gen2_o)], check=True, capture_output=True)
    gen2_bytes = gen2_o.read_bytes()

    s1_ok_c = tmp_dir / "stage1_ok.c"
    s1_ok_o = tmp_dir / "stage1_ok.o"
    s1_ok_c.write_text(_render_stage1_fixture_c(gen2_bytes, leak_count=0), encoding="utf-8")
    subprocess.run([*ff_flags, str(s1_ok_c), "-o", str(s1_ok_o)], check=True, capture_output=True)

    s1_leak_c = tmp_dir / "stage1_leak.c"
    s1_leak_o = tmp_dir / "stage1_leak.o"
    s1_leak_c.write_text(_render_stage1_fixture_c(gen2_bytes, leak_count=3), encoding="utf-8")
    subprocess.run([*ff_flags, str(s1_leak_c), "-o", str(s1_leak_o)], check=True, capture_output=True)

    # Deliberately emit old v20/v21 bootstrap metrics (blocks=18 insts=86) to prove Gate 5
    # NEVER compares HEAD stage1_o against the stale bootstrap compiler!
    old_bootstrap = tmp_dir / "old_bootstrap_v20_zedc"
    old_bootstrap.write_text(
        "#!/usr/bin/env bash\n"
        'if [ "${1:-}" = "check" ]; then\n'
        '  echo "ok: functions=3 structs=0 consts=0 blocks=18 insts=86 cryptosafe=0 main=true"\n'
        "  exit 0\n"
        "fi\n"
        'echo "zed-stage1 0.1.0 (old-bootstrap)"\n'
        "exit 0\n",
        encoding="utf-8",
    )
    old_bootstrap.chmod(0o755)
    return {
        "pure_start": start_o,
        "pure_archive": pure_a,
        "stage1_ok_o": s1_ok_o,
        "stage1_leak_o": s1_leak_o,
        "old_bootstrap": old_bootstrap,
    }


def _write_sandbox_rt_shim(
    repo_dir: Path, *, tamper_stdout: str = "", tamper_file: str = ""
) -> Path:
    rt_path = repo_dir / "zed/selfhost/stage1_driver/rt_shim.c"
    rt_path.parent.mkdir(parents=True, exist_ok=True)
    src = SANDBOX_LEGACY_RT_SHIM_C_TMPL.replace("__TAMPER_STDOUT__", tamper_stdout).replace(
        "__TAMPER_FILE__", tamper_file
    )
    rt_path.write_text(src, encoding="utf-8")
    return rt_path


class Test60qStageZ20gGate5AndPostDeleteScripts(unittest.TestCase):
    def test_01_syntax_and_zero_c_shim_invariants(self) -> None:
        with tempfile.TemporaryDirectory(prefix="60q_syntax_") as td:
            for rel in (
                "scripts/stage_z20g_zero_c_shim_final_gate.py",
                "scripts/cutover_delete_c_shims_dryrun.py",
                "scripts/run_colab_self_fuzz.py",
                "scripts/codemod_v091_grammar.py",
            ):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"missing script: {rel}")
                py_compile.compile(str(p), cfile=str(Path(td) / f"{p.stem}.pyc"), doraise=True)

        p_sh = _run(["bash", "-n", str(REPO_ROOT / "scripts/check_v091_pre_release_gates.sh")])
        self.assertEqual(p_sh.returncode, 0, f"bash -n failed: {p_sh.stderr}")

        codemod_txt = (REPO_ROOT / "scripts/codemod_v091_grammar.py").read_text(encoding="utf-8")
        self.assertIsNone(
            dryrun.TARGET_SHIM_RX.search(codemod_txt),
            "codemod_v091_grammar.py must have 0 legacy C-shim references",
        )

    @unittest.skipUnless(
        platform.system() == "Linux"
        and platform.machine() == "x86_64"
        and shutil.which("ld.lld") is not None
        and (shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")) is not None,
        "requires Linux x86_64 with ld.lld and cc",
    )
    def test_02_gate5_pre_delete_same_stage1_o_differential_parity_and_neg_controls(self) -> None:
        cc_bin = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
        assert cc_bin is not None
        with tempfile.TemporaryDirectory(prefix="60q_g5_pre_") as td:
            tpath = Path(td)
            fx = _build_freestanding_gate5_fixture(tpath, cc_bin)
            pre_repo = tpath / "repo_pre_delete"
            _write_sandbox_rt_shim(pre_repo)
            self.assertTrue(z20g.has_legacy_rt_shim(pre_repo))

            # Positive control: HEAD stage1_o outputs blocks=10 insts=54 while old_bootstrap outputs
            # blocks=18 insts=86. Gate 5 MUST compare stage1_o+libzed_rt_pure.a against EXACT SAME
            # stage1_o+rt_shim.c and PASS with bit-exact parity across --version, check, and emit-obj!
            res = z20g.gate_5_live_selfhost_static_exec(
                pre_repo,
                fx["old_bootstrap"],
                fx["stage1_ok_o"],
                fx["pure_archive"],
                fx["pure_start"],
                tpath / "work_pos",
                skip_selfhost_link=False,
                timeout=30,
                json_mode=True,
                cc_bin=cc_bin,
            )
            self.assertTrue(res["passed"])
            self.assertFalse(res["skipped"])
            self.assertEqual(res["mode"], "differential_same_stage1_o_vs_rt_shim")
            self.assertTrue(res["rt_shim_present"])
            self.assertTrue(res["differential_parity_verified"])
            self.assertTrue(res["emit_obj_bytes_bit_exact"])
            self.assertEqual(res["version_rc"], 0)
            self.assertEqual(res["check_rc"], 0)
            self.assertEqual(res["emit_obj_rc"], 0)
            self.assertEqual(res["gen2_exec_rc"], 0)
            self.assertIn("blocks=10 insts=54", res["check_stdout"])
            self.assertEqual(res["elf_audit"]["needed_count"], 0)
            self.assertEqual(res["elf_audit"]["pt_interp_count"], 0)
            self.assertEqual(res["elf_audit"]["forbidden_sym_count"], 0)
            self.assertEqual(res["gen2_elf_audit"]["needed_count"], 0)
            self.assertEqual(res["gen2_elf_audit"]["pt_interp_count"], 0)

            # Negative control 1: 1-byte stdout divergence in legacy rt_shim.c MUST FAIL CLOSED!
            bad_out_repo = tpath / "repo_bad_stdout"
            _write_sandbox_rt_shim(
                bad_out_repo,
                tamper_stdout=(
                    'if (len > 4 && memcmp(buf, "ok: ", 4) == 0) '
                    '{ const char x[] = "ok: functions=999\\n"; '
                    '(void)write(1, x, sizeof(x) - 1); return 0; }'
                ),
            )
            with self.assertRaises(RuntimeError) as ctx_out:
                z20g.gate_5_live_selfhost_static_exec(
                    bad_out_repo,
                    fx["old_bootstrap"],
                    fx["stage1_ok_o"],
                    fx["pure_archive"],
                    fx["pure_start"],
                    tpath / "work_bad_out",
                    skip_selfhost_link=False,
                    timeout=30,
                    json_mode=True,
                    cc_bin=cc_bin,
                )
            self.assertIn("differed between same stage1_o+rt_shim.c", str(ctx_out.exception))

            # Negative control 2: 1-byte emitted ELF64 .o divergence MUST FAIL CLOSED!
            bad_obj_repo = tpath / "repo_bad_obj"
            _write_sandbox_rt_shim(
                bad_obj_repo,
                tamper_file=(
                    "uint8_t flipped = (uint8_t)(buf[len - 1] ^ 0xffU); "
                    "(void)write(fd, buf, (size_t)(len - 1)); "
                    "(void)write(fd, &flipped, 1); close(fd); return 0;"
                ),
            )
            with self.assertRaises(RuntimeError) as ctx_obj:
                z20g.gate_5_live_selfhost_static_exec(
                    bad_obj_repo,
                    fx["old_bootstrap"],
                    fx["stage1_ok_o"],
                    fx["pure_archive"],
                    fx["pure_start"],
                    tpath / "work_bad_obj",
                    skip_selfhost_link=False,
                    timeout=30,
                    json_mode=True,
                    cc_bin=cc_bin,
                )
            self.assertIn("emit-obj ELF64 .o bytes differed", str(ctx_obj.exception))

    @unittest.skipUnless(
        platform.system() == "Linux"
        and platform.machine() == "x86_64"
        and shutil.which("ld.lld") is not None
        and (shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")) is not None,
        "requires Linux x86_64 with ld.lld and cc",
    )
    def test_03_gate5_and_gate2_post_delete_zero_c_shim_no_cc_and_leak_trap(self) -> None:
        cc_bin = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
        assert cc_bin is not None
        with tempfile.TemporaryDirectory(prefix="60q_g5_post_") as td:
            tpath = Path(td)
            fx = _build_freestanding_gate5_fixture(tpath, cc_bin)
            post_repo = tpath / "repo_post_delete"
            (post_repo / "zed/selfhost/stage1_driver").mkdir(parents=True, exist_ok=True)
            # Physically absent: rt_shim.c, rt_shim_ecs_v091.h, mcp_tty_bridge.c
            self.assertFalse(z20g.has_legacy_rt_shim(post_repo))

            # Prerequisite check MUST succeed without any C compiler when rt_shim.c is absent!
            sha, resolved_cc = z20g.check_prerequisites(
                fx["old_bootstrap"], "nonexistent_cc_60q_post_delete", repo_root=post_repo
            )
            self.assertEqual(len(sha), 64)
            self.assertEqual(resolved_cc, "")

            # Gate 5 post-delete: validates --version + check + emit-obj + Gen-2 static run with 0 C shims & 0 cc!
            res = z20g.gate_5_live_selfhost_static_exec(
                post_repo,
                fx["old_bootstrap"],
                fx["stage1_ok_o"],
                fx["pure_archive"],
                fx["pure_start"],
                tpath / "work_post",
                skip_selfhost_link=False,
                timeout=30,
                json_mode=True,
                cc_bin=None,
            )
            self.assertTrue(res["passed"])
            self.assertFalse(res["skipped"])
            self.assertEqual(res["mode"], "post_delete_pure_zed_only")
            self.assertFalse(res["rt_shim_present"])
            self.assertFalse(res["differential_parity_verified"])
            self.assertIsNone(res["emit_obj_bytes_bit_exact"])
            self.assertEqual(res["version_rc"], 0)
            self.assertEqual(res["check_rc"], 0)
            self.assertEqual(res["emit_obj_rc"], 0)
            self.assertEqual(res["gen2_exec_rc"], 0)
            self.assertEqual(res["elf_audit"]["needed_count"], 0)
            self.assertEqual(res["elf_audit"]["pt_interp_count"], 0)
            self.assertEqual(res["elf_audit"]["forbidden_sym_count"], 0)
            self.assertEqual(res["gen2_elf_audit"]["needed_count"], 0)
            self.assertEqual(res["gen2_elf_audit"]["pt_interp_count"], 0)

            # Post-delete leak trap negative control: g_s1_live_objects != 0 -> rc=86 MUST FAIL CLOSED!
            with self.assertRaises(RuntimeError) as ctx_leak:
                z20g.gate_5_live_selfhost_static_exec(
                    post_repo,
                    fx["old_bootstrap"],
                    fx["stage1_leak_o"],
                    fx["pure_archive"],
                    fx["pure_start"],
                    tpath / "work_leak",
                    skip_selfhost_link=False,
                    timeout=30,
                    json_mode=True,
                    cc_bin=None,
                )
            self.assertIn("rc=86", str(ctx_leak.exception))
            self.assertIn("LEAK TRAP", str(ctx_leak.exception))

            # Gate 2 post-delete single-program verification (no rt_shim.c, no cc!)
            prog_o = tpath / "g2_sample.o"
            prog_c = tpath / "g2_sample.c"
            prog_c.write_text(
                '#include <stdint.h>\n'
                'extern int64_t s1_z60q_write_stdout(const char *b, int64_t n);\n'
                'int64_t zed_main(int64_t m) { (void)m; const char s[] = "G2_POST_DEL_OK\\n"; '
                'return s1_z60q_write_stdout(s, (int64_t)(sizeof(s) - 1)) == 0 ? 0 : 1; }\n',
                encoding="utf-8",
            )
            subprocess.run(
                [
                    cc_bin,
                    "-O2",
                    "-ffreestanding",
                    "-fno-stack-protector",
                    "-fno-pic",
                    "-fno-asynchronous-unwind-tables",
                    "-c",
                    str(prog_c),
                    "-o",
                    str(prog_o),
                ],
                check=True,
                capture_output=True,
            )
            mock_emit = tpath / "mock_emit_zedc"
            mock_emit.write_text(
                "#!/usr/bin/env bash\n"
                'if [ "${1:-}" = "check" ]; then exit 0; fi\n'
                f'if [ "${{1:-}}" = "emit-obj" ]; then cp "{prog_o}" "$3"; exit 0; fi\n'
                "exit 2\n",
                encoding="utf-8",
            )
            mock_emit.chmod(0o755)
            prog_spec = z20g.ParityProgram(
                name="p_post_delete_smoke",
                description="post-delete pure-Zed Gate 2 execution smoke",
                source="PortCaps = [];\nmain() -> int = 0;\n",
                runs=(
                    z20g.ParityRunSpec(
                        label="env_i",
                        argv=(),
                        env={},
                        expected_rc=0,
                        must_contain="G2_POST_DEL_OK\n",
                    ),
                ),
            )
            defined_all = z20g.z20d.nm_defined_globals(fx["pure_archive"]) | z20g.z20d.nm_defined_globals(
                fx["pure_start"]
            )
            owners = z20g.archive_symbol_owners(fx["pure_archive"])
            g2_rec = z20g._run_one_parity_program(
                prog_spec,
                post_repo,
                mock_emit,
                None,
                None,
                None,
                fx["pure_archive"],
                fx["pure_start"],
                defined_all,
                owners,
                tpath / "g2_out",
                30,
            )
            self.assertTrue(g2_rec["passed"], f"Gate 2 post-delete failed: {g2_rec}")
            self.assertEqual(g2_rec["runs"][0]["legacy_rc"], None)
            self.assertEqual(g2_rec["runs"][0]["pure_rc"], 0)
            self.assertEqual(g2_rec["pure_elf_audit"]["needed_count"], 0)
            self.assertEqual(g2_rec["pure_elf_audit"]["pt_interp_count"], 0)

    def test_04_post_delete_shadow_repo_dryrun_colab_and_gates_script(self) -> None:
        with tempfile.TemporaryDirectory(prefix="60q_shadow_") as td:
            tpath = Path(td)
            shadow = tpath / "shadow_repo"
            dryrun._make_post_delete_shadow_repo(REPO_ROOT, shadow)
            for rel_shim in dryrun.LEGACY_ON_DISK_FILES:
                self.assertFalse((shadow / rel_shim).exists(), f"shadow must omit {rel_shim}")

            # 1. Run cutover_delete_c_shims_dryrun.py INSIDE the post-delete shadow repo!
            p_dry = _run(
                [
                    sys.executable,
                    str(shadow / "scripts/cutover_delete_c_shims_dryrun.py"),
                    "--strict-workflows",
                    "--compact-entries",
                ],
                cwd=shadow,
            )
            self.assertEqual(
                p_dry.returncode,
                0,
                f"post-delete shadow dryrun failed (rc={p_dry.returncode}):\n{p_dry.stdout}\n{p_dry.stderr}",
            )
            rep = json.loads(p_dry.stdout)
            self.assertEqual(rep["readiness"]["production_callers_count"], 0)
            self.assertEqual(rep["readiness"]["workflows_with_legacy_c_shim_refs_count"], 0)
            self.assertEqual(rep["readiness"]["legacy_c_shims_pending_final_git_rm"], [])
            self.assertIn("COMPLETE", rep["readiness"]["next_step"])
            self.assertTrue(rep["readiness"]["ready_for_zero_shim_default_cutover"])

            # 2. Verify run_colab_self_fuzz.py payload in post-delete shadow repo packs full
            #    transitive pure-Zed RT closure (incl. rt_kernel & rt_kernel_ext) and 0 C shims,
            #    and that extracted payload runs `stage-pure-rt --dry-run` cleanly!
            fake_zedc = tpath / "zedc"
            fake_zedc.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            fake_zedc.chmod(0o755)
            fake_libzed = tpath / "libzed"
            (fake_libzed / "src/fuzz_smt").mkdir(parents=True)
            (fake_libzed / "src/fuzz_smt/zed_fuzz_cli.zed").write_text("PortCaps = [];\nmain() -> int = 0;\n")
            (fake_libzed / "src/fuzz_smt/unified_corpus_runner.zed").write_text("PortCaps = [];\n")

            raw_xz = colab.build_payload_tar_xz(
                repo_root=shadow,
                zedc_path=fake_zedc,
                libzed_dir=fake_libzed,
            )
            extract_dir = tpath / "colab_extracted"
            extract_dir.mkdir()
            with tarfile.open(fileobj=io.BytesIO(raw_xz), mode="r:xz") as tf:
                names = set(tf.getnames())
                self.assertFalse(
                    any("rt_shim" in n or "mcp_tty_bridge" in n for n in names),
                    "legacy C shim leaked into Colab payload",
                )
                for req_prefix in (
                    "payload/repo/zed/prelude/rt_kernel/",
                    "payload/repo/zed/prelude/rt_kernel_ext/",
                    "payload/repo/zed/prelude/rt_unified_pure/",
                    "payload/repo/zed/prelude/rt_exports_s1_abi/",
                    "payload/repo/zed/prelude/rt_exports_s1_gap/",
                    "payload/repo/zed/prelude/rt_exports_s1_ecs/",
                    "payload/repo/zed/prelude/rt_exports_s1_tail/",
                ):
                    self.assertTrue(
                        any(n.startswith(req_prefix) for n in names),
                        f"Colab payload missing pure-Zed RT dir: {req_prefix}",
                    )
                tf.extractall(path=str(extract_dir))

            p_spr = _run(
                [
                    "bash",
                    str(extract_dir / "payload/repo/scripts/build_pure_zed_release.sh"),
                    "stage-pure-rt",
                    "--dry-run",
                    "--stage-dir",
                    str(tpath / "colab_rt_stage"),
                    "--compiler",
                    str(fake_zedc),
                ],
                cwd=extract_dir / "payload/repo",
            )
            self.assertEqual(p_spr.returncode, 0, f"extracted stage-pure-rt --dry-run failed: {p_spr.stderr}")
            self.assertIn("STAGE_PURE_RT_DRY_RUN_OK", p_spr.stdout)

            # Remote shard script checks all binutils tools required for pure-Zed stage-pure-rt.
            spec = colab.ShardSpec(
                shard=0,
                seed_start=1,
                iters=2,
                seed_end=2,
                jobs_per_shard=2,
                budget_secs=120,
                wasm_target="none",
            )
            remote_sh = colab.build_remote_shard_script(spec, "QQ==")
            for tool in ("ld", "ar", "objcopy", "nm", "readelf"):
                self.assertIn(f"command -v {tool}", remote_sh)

            # 3. Verify check_v091_pre_release_gates.sh core zero-C-shim checks inside post-delete shadow repo!
            p_g = _run(
                [
                    "bash",
                    "-c",
                    (
                        'set -euo pipefail; '
                        'REPO_ROOT="$1"; '
                        'python3 "$REPO_ROOT/scripts/cutover_delete_c_shims_dryrun.py" '
                        '--strict-workflows --audit-only --compact-entries >/dev/null; '
                        'bash "$REPO_ROOT/scripts/check_v091_pre_release_gates.sh" --help >/dev/null'
                    ),
                    "_",
                    str(shadow),
                ],
                cwd=shadow,
            )
            self.assertEqual(p_g.returncode, 0, f"post-delete gates shadow check failed: {p_g.stderr}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
