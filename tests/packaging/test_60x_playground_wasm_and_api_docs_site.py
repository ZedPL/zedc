#!/usr/bin/env python3
"""Pre-v0.9.1 WASM Playground Rebuild & 1,372+ API Docs Site Verification (`agy60x`).

End-to-end packaging & site regression suite verifying Milestone B deliverables
for `https://zedpl.org/`:
1. `docs/site/wasm/zed_playground.wasm` exists, has exact POSIX mode `0644`
   (required so web servers and Firebase Hosting serve it cleanly), has a valid
   WebAssembly v1 binary header (`\\0asm\\x01\\x00\\x00\\x00`), and passes
   `wasm-validate` (when installed) with fail-closed RED-then-GREEN negative
   controls.
2. Both `node docs/site/tests/test_playground_wasm_e2e.mjs` and
   `node docs/site/runtime/test_playground_wasm_e2e.mjs` exit `rc=0` with
   `PLAYGROUND_WASM_E2E_OK`, 0 WASM imports, 6/6 ABI exports, exact BigInt
   `fact(25) == 15511210043330985984000000`, loop generations (`acc'`/`.acc`),
   algebraic reduction `>< (+)` + `1`, and Hurwitz algebras (`complex`/`quat`/`oct`).
   When a pure-Zed compiler supporting `emit-wasm` (e.g. `/tmp/s1_v25`) plus
   `wasmtime` and `wasm-validate` are present, also live-verifies pure-Zed
   WASM32 `emit-wasm` on dotted `.acc`/`.acc'`, C61 exact BigInt `fact(25)`,
   unparenthesized `x >< (+) + 1`, and `docs/site/wasm/playground_inspect.zed`.
3. `node docs/site/tests/verify_site.mjs` exits `rc=0` with valid JSON summary,
   and `node docs/site/runtime/test_design_hygiene.mjs` exits `rc=0`.
4. `docs/site/api/` contains `>= 1372` API doc module pages AND `>= 1372`
   documented API items (`class="card api-item"`), all world-readable `0644`,
   zero broken local links/anchors (`node docs/site/tests/test_api_docs_and_links.mjs`
   `rc=0`), zero stale `zedlang` branding (`@ZedLang` X/Twitter handle/URL and
   `zedpl.zed-language-server` extension ID sole exceptions), and passes
   `scripts/update_docs_site_release.sh --tag v0.9.1 --skip-npm-test` (`rc=0`).
"""

from __future__ import annotations

import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
SITE_DIR = REPO_ROOT / "docs" / "site"
WASM_PATH = SITE_DIR / "wasm" / "zed_playground.wasm"
API_DIR = SITE_DIR / "api"
E2E_TESTS_ENTRY = SITE_DIR / "tests" / "test_playground_wasm_e2e.mjs"
E2E_RUNTIME_ENTRY = SITE_DIR / "runtime" / "test_playground_wasm_e2e.mjs"
VERIFY_SITE = SITE_DIR / "tests" / "verify_site.mjs"
API_DOCS_TEST = SITE_DIR / "tests" / "test_api_docs_and_links.mjs"
DESIGN_HYGIENE_TEST = SITE_DIR / "runtime" / "test_design_hygiene.mjs"
UPDATE_SITE_SCRIPT = REPO_ROOT / "scripts" / "update_docs_site_release.sh"

MIN_API_DOC_ITEMS = 1372
MIN_API_MODULE_PAGES = 1372
WASM_MAGIC_V1 = b"\x00asm\x01\x00\x00\x00"

BRANDING_RE = re.compile(r"(?<![A-Za-z0-9_])zed[-_]?lang(?:_[A-Za-z0-9_]+)?(?![A-Za-z0-9_])", re.I)
EXEMPT_X_HANDLE_URL_RE = re.compile(r"(?:https?://)?(?:twitter\.com|x\.com)/ZedLang(?![A-Za-z0-9_])")
EXEMPT_X_HANDLE_RE = re.compile(r"(?<![A-Za-z0-9_])@ZedLang(?![A-Za-z0-9_])")
EXEMPT_VSCODE_EXT_RE = re.compile(r"zedpl\.zed-language-server(?![A-Za-z0-9_-])")


def _check_wasm_mode_0644(path: Path) -> bool:
    return path.is_file() and stat.S_IMODE(path.stat().st_mode) == 0o644


def _check_wasm_magic(raw: bytes) -> bool:
    return len(raw) >= 8 and raw[:8] == WASM_MAGIC_V1


def _find_stale_branding(text: str) -> list[str]:
    """Return stale zedlang branding hits after stripping only @ZedLang X handle/URL & extension ID."""
    cleaned = EXEMPT_X_HANDLE_URL_RE.sub("", text)
    cleaned = EXEMPT_X_HANDLE_RE.sub("", cleaned)
    cleaned = EXEMPT_VSCODE_EXT_RE.sub("", cleaned)
    return [m.group(0) for m in BRANDING_RE.finditer(cleaned)]


def _resolve_emit_wasm_compiler() -> Path | None:
    candidates = [
        Path(os.environ["ZEDC"]) if os.environ.get("ZEDC") else None,
        Path("/tmp/s1_v25"),
    ]
    for cand in candidates:
        if cand is None or not (cand.is_file() and os.access(cand, os.X_OK)):
            continue
        probe = subprocess.run([str(cand), "--help"], capture_output=True, text=True, check=False)
        if "emit-wasm" in (probe.stdout + probe.stderr):
            return cand
    return None


def _resolve_wasmtime() -> Path | None:
    found = shutil.which("wasmtime")
    if found:
        return Path(found)
    fallback = Path("/home/luke/.cargo/bin/wasmtime")
    if fallback.is_file() and os.access(fallback, os.X_OK):
        return fallback
    return None


class Test60xPlaygroundWasmAndApiDocsSite(unittest.TestCase):
    """Pre-v0.9.1 WASM playground & 1,372+ API docs site regression tests."""

    def test_01_playground_wasm_mode_0644_header_and_wasm_validate(self) -> None:
        # RED-then-GREEN negative controls for mode 0644 and WASM v1 magic checks.
        with tempfile.TemporaryDirectory(prefix="zed_60x_wasm_neg_") as td:
            bad_mode_file = Path(td) / "bad_mode.wasm"
            bad_mode_file.write_bytes(WASM_MAGIC_V1)
            os.chmod(bad_mode_file, 0o600)
            self.assertFalse(
                _check_wasm_mode_0644(bad_mode_file),
                "fail-closed mode control must reject 0600 WASM artifact",
            )
            self.assertFalse(
                _check_wasm_magic(b"(module)"),
                "fail-closed magic control must reject non-binary WAT payload",
            )

        self.assertTrue(WASM_PATH.is_file(), f"Missing playground WASM: {WASM_PATH}")
        actual_mode = stat.S_IMODE(WASM_PATH.stat().st_mode)
        self.assertEqual(
            actual_mode,
            0o644,
            f"docs/site/wasm/zed_playground.wasm mode is {oct(actual_mode)}, expected 0o644",
        )
        raw = WASM_PATH.read_bytes()
        self.assertGreater(len(raw), 100_000, f"zed_playground.wasm unexpectedly small: {len(raw)}B")
        self.assertTrue(_check_wasm_magic(raw), "zed_playground.wasm has invalid WebAssembly v1 header")

        wasm_validate = shutil.which("wasm-validate")
        if wasm_validate:
            val_res = subprocess.run(
                [wasm_validate, str(WASM_PATH)],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                val_res.returncode,
                0,
                f"wasm-validate failed on {WASM_PATH} (rc={val_res.returncode}): {val_res.stderr}",
            )

    def test_02_playground_wasm_e2e_rc0_and_head_wasm_codegen_probes(self) -> None:
        for entry in (E2E_TESTS_ENTRY, E2E_RUNTIME_ENTRY):
            self.assertTrue(entry.is_file(), f"Missing E2E test entrypoint: {entry}")
            proc = subprocess.run(
                ["node", str(entry)],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"{entry.relative_to(REPO_ROOT)} failed (rc={proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
            )
            self.assertIn("PLAYGROUND_WASM_E2E_OK:", proc.stdout)
            self.assertIn("imports=0", proc.stdout)
            self.assertIn("exports=6/6", proc.stdout)

        # Verify pure-Zed HEAD compiler emit-wasm on .acc/.acc', C61 fact(25), >< (+) + 1, and playground_inspect.zed.
        zedc = _resolve_emit_wasm_compiler()
        wasmtime = _resolve_wasmtime()
        wasm_validate = shutil.which("wasm-validate")
        if zedc is not None:
            inspect_chk = subprocess.run(
                [str(zedc), "check", str(SITE_DIR / "wasm" / "playground_inspect.zed")],
                cwd=REPO_ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                inspect_chk.returncode,
                0,
                f"{zedc} check playground_inspect.zed failed: {inspect_chk.stdout}\n{inspect_chk.stderr}",
            )

            with tempfile.TemporaryDirectory(prefix="zed_60x_head_wasm_") as td:
                td_path = Path(td)

                # Unparenthesized `x >< (+) + 1` check under HEAD compiler.
                reduce_src = td_path / "reduce_prec.zed"
                reduce_src.write_text(
                    "PortCaps = [];\n"
                    "main() -> int {\n"
                    "  x = [1, 2, 3, 4];\n"
                    "  x >< (+) + 1 else #empty -> @sentinel 0\n"
                    "}\n",
                    encoding="utf-8",
                )
                r_chk = subprocess.run(
                    [str(zedc), "check", str(reduce_src)],
                    cwd=REPO_ROOT,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(
                    r_chk.returncode,
                    0,
                    f"{zedc} check `x >< (+) + 1` failed: {r_chk.stdout}\n{r_chk.stderr}",
                )

                # Dotted `.acc` / `.acc'` emit-wasm + wasm-validate + wasmtime execution.
                dot_src = td_path / "dot_acc.zed"
                dot_wasm = td_path / "dot_acc.wasm"
                dot_src.write_text(
                    "PortCaps = [];\n"
                    "main() -> int = loop i {\n"
                    "  initial .acc = 0;\n"
                    "  while i < 5;\n"
                    "  .acc' = .acc + i;\n"
                    "}.acc;\n",
                    encoding="utf-8",
                )
                r_dot = subprocess.run(
                    [str(zedc), "emit-wasm", str(dot_src), str(dot_wasm)],
                    cwd=REPO_ROOT,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(r_dot.returncode, 0, f"emit-wasm .acc/.acc' failed: {r_dot.stderr}")
                if wasm_validate:
                    self.assertEqual(
                        subprocess.run([wasm_validate, str(dot_wasm)], check=False).returncode,
                        0,
                        "wasm-validate rejected dot_acc.wasm",
                    )
                if wasmtime:
                    wt_dot = subprocess.run([str(wasmtime), str(dot_wasm)], capture_output=True, text=True, check=False)
                    self.assertEqual(wt_dot.returncode, 10, f"dot_acc.wasm expected exit 10, got {wt_dot.returncode}")

                # C61 exact BigInt fact(25) emit-wasm + wasm-validate + wasmtime stdout check.
                f25_src = td_path / "fact25.zed"
                f25_wasm = td_path / "fact25.wasm"
                f25_src.write_text(
                    "PortCaps = [];\n"
                    "fact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);\n"
                    "main() -> int {\n"
                    '  m.stdout <- "${fact(25)}\\n";\n'
                    "  0\n"
                    "}\n",
                    encoding="utf-8",
                )
                r_f25 = subprocess.run(
                    [str(zedc), "emit-wasm", str(f25_src), str(f25_wasm)],
                    cwd=REPO_ROOT,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(r_f25.returncode, 0, f"emit-wasm fact(25) failed: {r_f25.stderr}")
                if wasm_validate:
                    self.assertEqual(
                        subprocess.run([wasm_validate, str(f25_wasm)], check=False).returncode,
                        0,
                        "wasm-validate rejected fact25.wasm",
                    )
                if wasmtime:
                    wt_f25 = subprocess.run([str(wasmtime), str(f25_wasm)], capture_output=True, text=True, check=False)
                    self.assertEqual(wt_f25.returncode, 0, f"fact25.wasm trapped/failed: {wt_f25.stderr}")
                    self.assertEqual(wt_f25.stdout.strip(), "15511210043330985984000000")

    def test_03_verify_site_and_design_hygiene_rc0(self) -> None:
        v_res = subprocess.run(
            ["node", str(VERIFY_SITE)],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            v_res.returncode,
            0,
            f"verify_site.mjs failed (rc={v_res.returncode}):\nSTDOUT:\n{v_res.stdout}\nSTDERR:\n{v_res.stderr}",
        )
        match = re.search(r"ZED_DOCS_VERIFY_JSON=(\{.*\})", v_res.stdout)
        self.assertIsNotNone(match, f"verify_site.mjs missing ZED_DOCS_VERIFY_JSON summary:\n{v_res.stdout}")
        summary = json.loads(match.group(1))
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["pageCount"], 26)
        self.assertGreaterEqual(summary["snippetsVerified"], 75)
        self.assertEqual(summary["renderedVisualizers"], 12)
        self.assertGreater(summary["wasmBytes"], 100_000)

        h_res = subprocess.run(
            ["node", str(DESIGN_HYGIENE_TEST)],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            h_res.returncode,
            0,
            f"test_design_hygiene.mjs failed (rc={h_res.returncode}):\nSTDOUT:\n{h_res.stdout}\nSTDERR:\n{h_res.stderr}",
        )
        self.assertIn("DESIGN_HYGIENE_OK", h_res.stdout)

    def test_04_api_docs_ge_1372_items_and_pages_zero_broken_links_and_clean_branding(self) -> None:
        # RED-then-GREEN branding negative & positive controls.
        for bad in ("https://zedlang.org", "ZedLang compiler", "zed-lang toolchain", "zed_lang_pkg"):
            self.assertTrue(
                bool(_find_stale_branding(bad)),
                f"fail-closed branding control missed stale token: {bad!r}",
            )
        for good in (
            "Follow @ZedLang or https://x.com/ZedLang or https://twitter.com/ZedLang",
            "VS Code extension zedpl.zed-language-server",
            "https://zedpl.org/",
        ):
            self.assertEqual(
                _find_stale_branding(good),
                [],
                f"branding control falsely flagged valid text: {good!r}",
            )

        self.assertTrue((API_DIR / "index.html").is_file(), "Missing docs/site/api/index.html")
        self.assertTrue((API_DIR / "style.css").is_file(), "Missing docs/site/api/style.css")
        self.assertTrue((API_DIR / "api.js").is_file(), "Missing docs/site/api/api.js")

        html_files = sorted(API_DIR.glob("*.html"))
        module_pages = [p for p in html_files if p.name != "index.html"]
        self.assertGreaterEqual(
            len(module_pages),
            MIN_API_MODULE_PAGES,
            f"Expected >= {MIN_API_MODULE_PAGES} API module HTML pages, found {len(module_pages)}",
        )
        zed_lib_pages = [p for p in module_pages if p.name.startswith("zed_lib_")]
        libzed_pages = [p for p in module_pages if p.name.startswith("libzed_")]
        self.assertGreaterEqual(len(zed_lib_pages), 1000, f"Expected >= 1000 zed_lib pages, found {len(zed_lib_pages)}")
        self.assertGreaterEqual(len(libzed_pages), 400, f"Expected >= 400 libzed pages, found {len(libzed_pages)}")

        total_items = 0
        bad_modes: list[str] = []
        branding_hits: list[str] = []
        for p in html_files:
            mode = stat.S_IMODE(p.stat().st_mode)
            if mode != 0o644:
                bad_modes.append(f"{p.name}:{oct(mode)}")
            txt = p.read_text(encoding="utf-8")
            total_items += txt.count('class="card api-item"')
            if "zedlang" in txt.lower() or "zed-lang" in txt.lower() or "zed_lang" in txt.lower():
                hits = _find_stale_branding(txt)
                if hits:
                    branding_hits.append(f"docs/site/api/{p.name}: {hits[:3]}")

        self.assertEqual(bad_modes, [], f"API HTML files must be mode 0644: {bad_modes[:10]}")
        self.assertGreaterEqual(
            total_items,
            MIN_API_DOC_ITEMS,
            f"Expected >= {MIN_API_DOC_ITEMS} API doc items, found {total_items}",
        )

        # Verify index.html header matches disk counts.
        idx_txt = (API_DIR / "index.html").read_text(encoding="utf-8")
        meta_m = re.search(r'<p class="filter-meta">(\d+) modules &middot; (\d+) indexed symbols</p>', idx_txt)
        self.assertIsNotNone(meta_m, "docs/site/api/index.html missing module/symbol filter-meta summary")
        self.assertEqual(int(meta_m.group(1)), len(module_pages))
        self.assertEqual(int(meta_m.group(2)), total_items)

        # Also check non-API site shell & curriculum JSON pages for stale zedlang branding.
        shell_files = [
            SITE_DIR / "index.html",
            SITE_DIR / "benchmarks.html",
            SITE_DIR / "landing.js",
            SITE_DIR / "app.js",
            SITE_DIR / "toc.json",
            *sorted((SITE_DIR / "pages").glob("*.json")),
        ]
        for sf in shell_files:
            hits = _find_stale_branding(sf.read_text(encoding="utf-8"))
            if hits:
                branding_hits.append(f"{sf.relative_to(REPO_ROOT).as_posix()}: {hits[:3]}")
        self.assertEqual(branding_hits, [], "Stale zedlang branding found:\n" + "\n".join(branding_hits[:20]))

        # Run Node API docs link/anchor/CSP/version-free regression suite.
        api_test = subprocess.run(
            ["node", str(API_DOCS_TEST)],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            api_test.returncode,
            0,
            f"test_api_docs_and_links.mjs failed (rc={api_test.returncode}):\n"
            f"STDOUT:\n{api_test.stdout}\nSTDERR:\n{api_test.stderr}",
        )
        self.assertIn("API_DOCS_AND_LINKS_TESTS_OK", api_test.stdout)

        # Run release site updater in verification mode against refreshed docs/site/.
        upd_res = subprocess.run(
            ["bash", str(UPDATE_SITE_SCRIPT), "--tag", "v0.9.1", "--skip-npm-test"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            upd_res.returncode,
            0,
            f"update_docs_site_release.sh verification failed (rc={upd_res.returncode}):\n"
            f"STDOUT:\n{upd_res.stdout}\nSTDERR:\n{upd_res.stderr}",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
