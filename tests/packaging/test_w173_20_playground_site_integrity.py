#!/usr/bin/env python3
"""Wave 173 (w173_20) Playground WASM Build & Site E2E Integrity Test Suite.

Audits and regression-tests:
  1. Playground WASM build scripts (`docs/site/wasm/build_playground_wasm.sh`,
     `docs/site/wasm/build_zedc_wasm.sh`, `scripts/update_playground_wasm.sh`,
     `scripts/update_docs_site_release.sh`, `docs/site/tests/build_wasm.mjs`)
     for valid bash syntax, atomic staging, and `chmod 0644` enforcement.
  2. `docs/site/wasm/zed_playground.wasm` binary header & git mode `100644`.
  3. Zero stale `zedlang` URLs across `docs/site/` and playground build scripts,
     plus negative rejection in `scripts/update_docs_site_release.sh`.
  4. Strict `.acc`/`;` syntax examples across `docs/site/index.html`,
     `docs/site/landing.js`, and `docs/site/pages/*.json`, verified live
     against `zed_playground.wasm`.
  5. `docs/site/runtime/playground_wasm.js` & `docs/site/playground_worker.js`
     error reporting (HTTP errors, download timeout, WASM traps with secondary
     `dealloc` trap isolation, out-of-bounds buffer, malformed JSON, worker
     unknown-op handling) and full Node.js E2E verification.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SITE_DIR = REPO_ROOT / "docs" / "site"
WASM_DIR = SITE_DIR / "wasm"
SCRIPTS_DIR = REPO_ROOT / "scripts"


def _run(cmd: list[str], cwd: Path = REPO_ROOT, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


class TestW17320PlaygroundSiteIntegrity(unittest.TestCase):
    def test_01_build_scripts_bash_syntax_and_chmod_0644(self) -> None:
        shell_scripts = [
            WASM_DIR / "build_playground_wasm.sh",
            WASM_DIR / "build_zedc_wasm.sh",
            SCRIPTS_DIR / "update_playground_wasm.sh",
            SCRIPTS_DIR / "update_docs_site_release.sh",
        ]
        for script in shell_scripts:
            self.assertTrue(script.is_file(), f"missing script: {script}")
            res = _run(["bash", "-n", str(script)])
            self.assertEqual(res.returncode, 0, f"bash -n failed for {script}:\n{res.stderr}")

        pg_build = (WASM_DIR / "build_playground_wasm.sh").read_text(encoding="utf-8")
        self.assertIn("set -euo pipefail", pg_build)
        self.assertIn('chmod 0644 "$OUT_WASM"', pg_build)
        self.assertIn('chmod 0644 "$PURE_ABI_OUT"', pg_build)
        self.assertIn('chmod 0644 "$PROMOTE_TMP"', pg_build)
        self.assertIn("mktemp -d", pg_build)
        self.assertIn(".zed_playground.promote.", pg_build)

        zedc_wasm_build = (WASM_DIR / "build_zedc_wasm.sh").read_text(encoding="utf-8")
        self.assertIn("set -euo pipefail", zedc_wasm_build)
        self.assertGreaterEqual(zedc_wasm_build.count("chmod 0644"), 2)

        release_sh = (SCRIPTS_DIR / "update_docs_site_release.sh").read_text(encoding="utf-8")
        self.assertIn('chmod 0644 "$WASI_WASM_STAGE"', release_sh)
        self.assertIn('chmod 0644 "$PG_WASM_STAGE"', release_sh)

        build_wasm_mjs = (SITE_DIR / "tests" / "build_wasm.mjs").read_text(encoding="utf-8")
        self.assertIn("0o644", build_wasm_mjs)
        self.assertIn("chmodSync", build_wasm_mjs)

    def test_02_playground_wasm_artifact_header_and_git_mode_0644(self) -> None:
        wasm_path = WASM_DIR / "zed_playground.wasm"
        self.assertTrue(wasm_path.is_file(), f"missing {wasm_path}")
        raw = wasm_path.read_bytes()
        self.assertGreaterEqual(len(raw), 8)
        self.assertEqual(raw[:8], b"\x00asm\x01\x00\x00\x00", "invalid WebAssembly magic/version header")

        # Verify git index records 100644 (non-executable) for zed_playground.wasm.
        git_ls = _run(["git", "ls-files", "-s", "docs/site/wasm/zed_playground.wasm"])
        self.assertEqual(git_ls.returncode, 0, git_ls.stderr)
        line = git_ls.stdout.strip()
        self.assertTrue(line.startswith("100644 "), f"expected git mode 100644, got: {line!r}")

    def test_03_zero_stale_zedlang_urls_in_site_and_build_scripts(self) -> None:
        zedlang_url_re = re.compile(r"(?:https?://[^\s\"'<>]*zedlang|\bzedlang\.org\b)", re.IGNORECASE)
        zedlang_token_re = re.compile(r"\bzedlang\b", re.IGNORECASE)
        binary_exts = {".wasm", ".png", ".jpg", ".jpeg", ".ico", ".woff", ".woff2", ".gif"}

        violations: list[str] = []
        for path in sorted(SITE_DIR.rglob("*")):
            if not path.is_file() or path.suffix.lower() in binary_exts:
                continue
            text = path.read_text(encoding="utf-8", errors="ignore")
            rel = path.relative_to(REPO_ROOT).as_posix()
            for lineno, line in enumerate(text.splitlines(), 1):
                if zedlang_url_re.search(line) or zedlang_token_re.search(line):
                    violations.append(f"{rel}:{lineno}: {line.strip()[:120]}")

        for script in [
            WASM_DIR / "build_playground_wasm.sh",
            WASM_DIR / "build_zedc_wasm.sh",
            SCRIPTS_DIR / "update_playground_wasm.sh",
        ]:
            text = script.read_text(encoding="utf-8", errors="ignore")
            rel = script.relative_to(REPO_ROOT).as_posix()
            for lineno, line in enumerate(text.splitlines(), 1):
                if zedlang_url_re.search(line) or zedlang_token_re.search(line):
                    violations.append(f"{rel}:{lineno}: {line.strip()[:120]}")

        self.assertEqual(violations, [], "stale zedlang references found:\n" + "\n".join(violations[:20]))

    def test_04_update_docs_site_release_rejects_stale_zedlang_url(self) -> None:
        with tempfile.TemporaryDirectory(prefix="w173_20_zedlang_neg_") as tmp:
            tmp_site = Path(tmp) / "site"
            api_dir = tmp_site / "api"
            wasm_dir = tmp_site / "wasm"
            api_dir.mkdir(parents=True)
            wasm_dir.mkdir(parents=True)

            (tmp_site / "index.html").write_text("<!doctype html><html><body>Playground</body></html>\n")
            (tmp_site / "styles.css").write_text("body{}\n")
            shutil.copy2(REPO_ROOT / "packaging" / "install.sh", tmp_site / "install.sh")
            shutil.copy2(REPO_ROOT / "packaging" / "install.ps1", tmp_site / "install.ps1")
            shutil.copy2(WASM_DIR / "zed_playground.wasm", wasm_dir / "zed_playground.wasm")
            (api_dir / "index.html").write_text(
                '<!doctype html><html><body>'
                '<a href="../index.html">Back</a>'
                '<a class="doc-sym-link" href="https://zedlang.org/docs">stale</a>'
                "</body></html>\n",
                encoding="utf-8",
            )

            res = _run(
                [
                    "bash",
                    str(SCRIPTS_DIR / "update_docs_site_release.sh"),
                    "--tag",
                    "v0.9.1",
                    "--site-dir",
                    str(tmp_site),
                    "--skip-npm-test",
                ]
            )
            self.assertNotEqual(res.returncode, 0, "update_docs_site_release.sh must reject stale zedlang URL")
            combined = res.stdout + "\n" + res.stderr
            self.assertIn("stale zedlang URL", combined)

    def test_05_strict_dot_acc_and_semicolon_examples_static_and_live(self) -> None:
        index_html = (SITE_DIR / "index.html").read_text(encoding="utf-8")
        # Embedded Kintex-7 example must use explicit .acc / .acc' with initial .acc.
        self.assertIn("initial</span> <span class=\"tok-dotfield\">.acc</span>", index_html)
        self.assertIn("<span class=\"tok-primed\">.acc'</span>", index_html)

        legacy_patterns = [
            ("walrus :=", re.compile(r":=")),
            ("legacy let", re.compile(r"\blet\s+[a-zA-Z_]\w*\s*=")),
            ("legacy fn", re.compile(r"\bfn\s+[a-zA-Z_]\w*\s*\(")),
        ]
        for jf in sorted((SITE_DIR / "pages").glob("*.json")):
            if jf.name == "index.json":
                continue
            data = json.loads(jf.read_text(encoding="utf-8"))
            for item in list(data.get("examples", [])) + list(data.get("experiments", [])):
                code = item.get("code", "")
                if not isinstance(code, str) or not code.strip():
                    continue
                for label, rx in legacy_patterns:
                    self.assertIsNone(
                        rx.search(code),
                        f"{jf.name} ({item.get('id') or item.get('title')}): forbidden {label}",
                    )

        # Live-verify all landing.js + pages/*.json examples and strict .acc/; loops via zed_playground.wasm.
        node_script = r"""
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const repoRoot = process.argv[1];
const wasmUrl = pathToFileURL(path.join(repoRoot, 'docs/site/wasm/zed_playground.wasm'));
const { loadPlaygroundCompiler } = await import(
  pathToFileURL(path.join(repoRoot, 'docs/site/runtime/playground_wasm.js')).href
);
const { SHOWCASE_EXAMPLES } = await import(
  pathToFileURL(path.join(repoRoot, 'docs/site/landing.js')).href
);

const compiler = await loadPlaygroundCompiler(wasmUrl);

// 1. All landing showcase examples pass check + eval and match canonical expected.
for (const ex of SHOWCASE_EXAMPLES) {
  const chk = compiler.check(ex.code);
  assert.equal(chk.ok, true, `landing ${ex.id} check failed: ${JSON.stringify(chk)}`);
  const ev = compiler.evaluate(ex.code);
  assert.equal(ev.ok, true, `landing ${ex.id} eval failed: ${JSON.stringify(ev)}`);
  assert.equal(ev.canonical, ex.expected, `landing ${ex.id} canonical mismatch`);
}

// 2. All pages/*.json non-error examples pass check + eval.
const pagesDir = path.join(repoRoot, 'docs/site/pages');
let checkedPages = 0;
for (const name of fs.readdirSync(pagesDir).filter((f) => f.endsWith('.json') && f !== 'index.json').sort()) {
  const page = JSON.parse(fs.readFileSync(path.join(pagesDir, name), 'utf8'));
  for (const item of [...(page.examples || []), ...(page.experiments || [])]) {
    if (!item.code || item.expectError || item.expectedError || item.mode === 'error') continue;
    const chk = compiler.check(item.code);
    assert.equal(chk.ok, true, `${name} check failed: ${JSON.stringify(chk)}`);
    const ev = compiler.evaluate(item.code);
    assert.equal(ev.ok, true, `${name} eval failed: ${JSON.stringify(ev)}`);
    checkedPages += 1;
  }
}

// 3. Explicit strict .acc/; loop forms evaluate cleanly.
const dotAccLoop = `
res = loop i {
  initial .acc = 0;
  while i < 5;
  .acc' = acc + (i + 1);
};
res.acc
`;
const chkDot = compiler.check(dotAccLoop);
assert.equal(chkDot.ok, true, `strict .acc loop check failed: ${JSON.stringify(chkDot)}`);
const evDot = compiler.evaluate(dotAccLoop);
assert.equal(evDot.ok, true, `strict .acc loop eval failed: ${JSON.stringify(evDot)}`);
assert.equal(evDot.value, '15');

console.log(`STRICT_SYNTAX_LIVE_OK: landing=${SHOWCASE_EXAMPLES.length} pages=${checkedPages}`);
"""
        res = _run(["node", "--input-type=module", "-e", node_script, str(REPO_ROOT)])
        self.assertEqual(res.returncode, 0, f"live strict syntax verification failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("STRICT_SYNTAX_LIVE_OK:", res.stdout)

    def test_06_playground_wasm_e2e_and_error_reporting_hardening(self) -> None:
        # 1. Existing full Node.js E2E test must pass.
        e2e = _run(["node", str(SITE_DIR / "runtime" / "test_playground_wasm_e2e.mjs")])
        self.assertEqual(e2e.returncode, 0, f"test_playground_wasm_e2e.mjs failed:\n{e2e.stdout}\n{e2e.stderr}")
        self.assertIn("PLAYGROUND_WASM_E2E_OK:", e2e.stdout)

        # 2. Hardened error reporting paths in playground_wasm.js & playground_worker.js.
        node_script = r"""
import assert from 'node:assert/strict';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const repoRoot = process.argv[1];
const {
  compilePlaygroundWasmModule,
  instantiatePlaygroundCompiler,
} = await import(pathToFileURL(path.join(repoRoot, 'docs/site/runtime/playground_wasm.js')).href);
const { createWorkerMessageHandler } = await import(
  pathToFileURL(path.join(repoRoot, 'docs/site/playground_worker.js')).href
);

function lebU32(n) {
  const out = [];
  let v = n >>> 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
  return out;
}
function lebI64(n) {
  const out = [];
  let v = BigInt(n);
  while (true) {
    const b = Number(v & 0x7fn);
    v >>= 7n;
    if ((v === 0n && (b & 0x40) === 0) || (v === -1n && (b & 0x40) !== 0)) {
      out.push(b);
      break;
    }
    out.push(b | 0x80);
  }
  return out;
}
function strBytes(s) {
  const b = Array.from(new TextEncoder().encode(s));
  return [...lebU32(b.length), ...b];
}
function sec(id, body) {
  return [id, ...lebU32(body.length), ...body];
}
function buildWasm({ deallocBody, evalBody, dataSegments = [] }) {
  const types = [
    [0x60, 1, 0x7f, 1, 0x7f],       // 0: (i32) -> i32 (alloc)
    [0x60, 2, 0x7f, 0x7f, 0],       // 1: (i32, i32) -> () (dealloc)
    [0x60, 2, 0x7f, 0x7f, 1, 0x7e], // 2: (i32, i32) -> i64 (eval/check/format)
  ];
  const typeSec = sec(1, [...lebU32(types.length), ...types.flat()]);
  const funcSec = sec(3, [...lebU32(5), 0, 1, 2, 2, 2]);
  const memSec = sec(5, [1, 0, 1]);
  const exportsList = [
    ['memory', 0x02, 0],
    ['alloc', 0x00, 0],
    ['dealloc', 0x00, 1],
    ['eval_zed', 0x00, 2],
    ['check_zed', 0x00, 3],
    ['format_zed', 0x00, 4],
  ];
  const exportSec = sec(7, [
    ...lebU32(exportsList.length),
    ...exportsList.flatMap(([n, k, idx]) => [...strBytes(n), k, ...lebU32(idx)]),
  ]);
  const okRet = [0, 0x42, ...lebI64((1024n << 32n) | 2n), 0x0b];
  const bodies = [
    [0, 0x41, ...lebU32(512), 0x0b], // alloc -> 512
    deallocBody,
    evalBody,
    okRet,
    okRet,
  ];
  const codeSec = sec(10, [
    ...lebU32(bodies.length),
    ...bodies.flatMap((b) => [...lebU32(b.length), ...b]),
  ]);
  const dataSec = dataSegments.length
    ? sec(11, [
        ...lebU32(dataSegments.length),
        ...dataSegments.flatMap(({ offset, bytes }) => [
          0, 0x41, ...lebU32(offset), 0x0b, ...lebU32(bytes.length), ...bytes,
        ]),
      ])
    : [];
  return new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...typeSec, ...funcSec, ...memSec, ...exportSec, ...codeSec, ...dataSec]);
}

// A. Trap in eval_zed + secondary trap in dealloc must still return structured E_WASM_TRAP diagnostic.
{
  const mod = await WebAssembly.compile(buildWasm({
    deallocBody: [0, 0x00, 0x0b], // unreachable!
    evalBody: [0, 0x00, 0x0b],    // unreachable!
  }));
  const compiler = await instantiatePlaygroundCompiler(mod);
  const res = compiler.evaluate('1 + 2');
  assert.equal(res.ok, false);
  assert.equal(res.trapped, true);
  assert.equal(res.diagnostics[0].code, 'E_WASM_TRAP');
}

// B. Out-of-bounds response buffer must throw E_WASM_BOUNDS (not raw RangeError).
{
  const mod = await WebAssembly.compile(buildWasm({
    deallocBody: [0, 0x0b],
    evalBody: [0, 0x42, ...lebI64((65500n << 32n) | 200n), 0x0b], // exceeds 65536B page
  }));
  const compiler = await instantiatePlaygroundCompiler(mod);
  assert.throws(
    () => compiler.evaluate('1 + 2'),
    (err) => err?.code === 'E_WASM_BOUNDS' && /out-of-bounds response buffer/i.test(err.message),
  );
}

// C. Malformed JSON response must throw E_WASM_BAD_JSON naming eval_zed.
{
  const badJson = Array.from(new TextEncoder().encode('{not-json'));
  const mod = await WebAssembly.compile(buildWasm({
    deallocBody: [0, 0x0b],
    evalBody: [0, 0x42, ...lebI64((1024n << 32n) | BigInt(badJson.length)), 0x0b],
    dataSegments: [{ offset: 1024, bytes: badJson }],
  }));
  const compiler = await instantiatePlaygroundCompiler(mod);
  assert.throws(
    () => compiler.evaluate('1 + 2'),
    (err) => err?.code === 'E_WASM_BAD_JSON' && /eval_zed.*malformed JSON/i.test(err.message),
  );
}

// D. HTTP 503 failure must attach E_WASM_HTTP + status + retryable.
{
  const origFetch = globalThis.fetch;
  try {
    globalThis.fetch = async () => ({ ok: false, status: 503, headers: new Headers() });
    await assert.rejects(
      () => compilePlaygroundWasmModule(new URL('https://example.invalid/zed_playground.wasm')),
      (err) =>
        err?.code === 'E_WASM_HTTP' &&
        err?.status === 503 &&
        err?.retryable === true &&
        /HTTP 503/.test(err.message),
    );
  } finally {
    globalThis.fetch = origFetch;
  }
}

// E. Worker handler reports unknown op cleanly and converts runtime traps.
{
  const handler = createWorkerMessageHandler(async () => ({
    evaluate() { throw new WebAssembly.RuntimeError('unreachable'); },
    check() { return { ok: true, diagnostics: [] }; },
    format() { return { ok: true, formatted: '' }; },
  }));
  const replies = [];
  await handler({ id: 1, op: 'evaluate', source: 'x' }, (r) => replies.push(r));
  assert.equal(replies[0].ok, true);
  assert.equal(replies[0].result.trapped, true);
  assert.equal(replies[0].result.diagnostics[0].code, 'E_WASM_TRAP');

  await handler({ id: 2, op: 'bogus_op', source: 'x' }, (r) => replies.push(r));
  assert.equal(replies[1].ok, false);
  assert.match(replies[1].error, /Unknown playground worker operation: bogus_op/);
}

console.log('ERROR_REPORTING_HARDENING_OK');
"""
        res = _run(["node", "--input-type=module", "-e", node_script, str(REPO_ROOT)])
        self.assertEqual(res.returncode, 0, f"error reporting hardening tests failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("ERROR_REPORTING_HARDENING_OK", res.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
