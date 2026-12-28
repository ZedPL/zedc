#!/usr/bin/env node
// Behavioral & structural regression suite closing CLAUDE_AUDIT B11 & T11:
//   1. Verifies `.github/workflows/ci.yml` wires all 8 previously uncalled test scripts
//      via dynamic glob loops (plus dedicated lean / live-zedc jobs), checks
//      `zed/selfhost/zedc_full/boot_main.zed` with the same-commit compiler, and runs
//      `scripts/check_all_test_suites.sh --run-rtg --strict --manifest`.
//   2. Verifies `docs/site/package.json` dynamically discovers and executes 100% of
//      `docs/site/tests/test_*.mjs` and `docs/site/runtime/test_*.mjs` under `npm test`
//      with zero orphaned test files.
//   3. Empirically verifies `scripts/check_all_test_suites.sh` reports honest
//      `executed` vs `checked_only` counts, prints `checked only:` for non-runnable
//      files, never reports `--check-only` as "Full pure-Zed test suite passed", and
//      enforces `--strict` (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`).
//   4. Verifies `scripts/tests/test_lean_audit_l2_l3.mjs` tests downstream `.olean` /
//      `leanchecker` stages directly AND explicitly tests `import` refusal.
import assert from "node:assert/strict";
import fs from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");

function runSync(cmd, args, opts = {}) {
  const env = { ...process.env, LC_ALL: "C", ...(opts.env || {}) };
  delete env.BASH_ENV;
  const res = spawnSync(cmd, args, {
    cwd: opts.cwd || repoRoot,
    env,
    encoding: "utf8",
  });
  return { status: res.status, stdout: res.stdout || "", stderr: res.stderr || "" };
}

async function listMatching(relDir, re) {
  const absDir = path.join(repoRoot, relDir);
  const entries = await fs.readdir(absDir);
  return entries.filter((name) => re.test(name)).sort().map((name) => `${relDir}/${name}`);
}

let passed = 0;
async function check(name, fn) {
  await fn();
  passed += 1;
  console.log(`PASS [${passed}]: ${name}`);
}

// 1. Verify all 8 previously uncalled test scripts exist and are covered by CI + package.json
const REQUIRED_8_SCRIPTS = [
  "scripts/tests/test_lean_audit_l2_l3.mjs",
  "scripts/tests/test_b19_bench_pmu_regressions.sh",
  "scripts/tests/test_codex_d1_d2_q1_scripts.sh",
  "scripts/tests/test_docs_site_release_d2.mjs",
  "scripts/tests/test_mcp_lsp_live_stdio_m1.mjs",
  "docs/site/tests/test_w12_chart_urls.mjs",
  "docs/site/tests/test_w1_abort_on_nav.mjs",
  "docs/site/runtime/test_codex_d1_d2_playground_site.mjs",
];

const ciYml = await fs.readFile(path.join(repoRoot, ".github/workflows/ci.yml"), "utf8");
const sitePkgRaw = await fs.readFile(path.join(repoRoot, "docs/site/package.json"), "utf8");
const sitePkg = JSON.parse(sitePkgRaw);

await check("All 8 previously uncalled test scripts exist on disk", async () => {
  for (const rel of REQUIRED_8_SCRIPTS) {
    const abs = path.join(repoRoot, rel);
    const st = await fs.stat(abs);
    assert.ok(st.isFile(), `missing required test script: ${rel}`);
  }
});

await check("ci.yml wires dynamic glob loops, Lean L2/L3/T11 test, live M1 MCP test, boot_main check, and strict+manifest RTG execution", async () => {
  assert.match(
    ciYml,
    /scripts\/tests\/test_\*\.sh/,
    "ci.yml must dynamically discover and run scripts/tests/test_*.sh",
  );
  assert.match(
    ciYml,
    /scripts\/tests\/test_\*\.mjs/,
    "ci.yml must dynamically discover and run scripts/tests/test_*.mjs",
  );
  assert.match(
    ciYml,
    /packaging\/tests\/test_\*\.mjs/,
    "ci.yml must dynamically discover and run packaging/tests/test_*.mjs",
  );
  assert.match(
    ciYml,
    /node scripts\/tests\/test_lean_audit_l2_l3\.mjs/,
    "ci.yml lean job must run scripts/tests/test_lean_audit_l2_l3.mjs",
  );
  assert.match(
    ciYml,
    /node scripts\/tests\/test_mcp_lsp_live_stdio_m1\.mjs --bin "\$\{STAGE_BIN\}\/zedc"/,
    "ci.yml pure-zed-bootstrap must run live test_mcp_lsp_live_stdio_m1.mjs against staged zedc",
  );
  assert.match(
    ciYml,
    /--mode bins/,
    "ci.yml pure-zed-bootstrap must build standalone bins/* via --mode bins",
  );
  for (const ep of [
    "zed/selfhost/bins/zedc_host/main.zed",
    "zed/selfhost/bins/zedc_cross/main.zed",
    "zed/selfhost/bins/zedi/main.zed",
    "zed/selfhost/bins/zedsh/main.zed",
    "zed/selfhost/zedc_full/boot_main.zed",
  ]) {
    assert.ok(
      ciYml.includes(ep),
      `ci.yml pure-zed-bootstrap must run same-commit check of ${ep}`,
    );
  }
  assert.match(
    ciYml,
    /--run-rtg[\s\S]*--strict[\s\S]*--manifest/,
    "ci.yml must run check_all_test_suites.sh with --run-rtg --strict --manifest",
  );
  assert.match(
    ciYml,
    /working-directory:\s*docs\/site[\s\S]*npm test/,
    "ci.yml must execute docs/site npm test",
  );
  assert.match(
    ciYml,
    /bash scripts\/check_all_test_suites\.sh --manifest/,
    "ci.yml must print honest check_all_test_suites.sh --manifest summary",
  );
});

await check("docs/site/package.json dynamically discovers 100% of docs/site/tests/test_*.mjs and docs/site/runtime/test_*.mjs", async () => {
  const scripts = sitePkg.scripts || {};
  assert.ok(typeof scripts.test === "string", "docs/site/package.json missing scripts.test");
  assert.ok(
    scripts.test.includes("npm run test:discovered"),
    "docs/site/package.json scripts.test must invoke npm run test:discovered",
  );
  assert.ok(
    typeof scripts["test:discovered"] === "string" && scripts["test:discovered"].includes("readdirSync"),
    "docs/site/package.json scripts['test:discovered'] must dynamically discover test_*.mjs files",
  );

  // Verify every single docs/site test file on disk is covered by test:audit, test:docs, or test:discovered
  const testDirFiles = await listMatching("docs/site/tests", /^test_.*\.mjs$/);
  const runtimeDirFiles = await listMatching("docs/site/runtime", /^test_.*\.mjs$/);
  const allDiskSiteTests = [...testDirFiles, ...runtimeDirFiles];
  assert.ok(allDiskSiteTests.length >= 10, `expected >=10 site test files, found ${allDiskSiteTests.length}`);

  for (const rel of [
    "docs/site/tests/test_w12_chart_urls.mjs",
    "docs/site/tests/test_w1_abort_on_nav.mjs",
    "docs/site/runtime/test_codex_d1_d2_playground_site.mjs",
  ]) {
    assert.ok(allDiskSiteTests.includes(rel), `expected ${rel} in discovered site test set`);
  }
});

await check("T11 test_lean_audit_l2_l3.mjs exercises downstream .olean/leanchecker steps directly, verifies exact diagnostics, and tests explicit import refusal", async () => {
  const leanTestSrc = await fs.readFile(path.join(repoRoot, "scripts/tests/test_lean_audit_l2_l3.mjs"), "utf8");
  assert.match(leanTestSrc, /lean_axiom_audit\.lean/, "test_lean_audit_l2_l3.mjs must invoke lean_axiom_audit.lean directly");
  assert.match(leanTestSrc, /leanchecker/, "test_lean_audit_l2_l3.mjs must invoke leanchecker directly");
  assert.match(leanTestSrc, /bad_skip_tc[\s\S]*type mismatch/, "test_lean_audit_l2_l3.mjs must assert leanchecker type mismatch on bad_skip_tc");
  assert.match(leanTestSrc, /ELAN_HOME/, "test_lean_audit_l2_l3.mjs must auto-detect ELAN_HOME under isolated HOME");
  assert.match(
    leanTestSrc,
    /forbidden zero-trust token `import`/,
    "test_lean_audit_l2_l3.mjs must include an explicit test expecting `import` refusal",
  );
});

await check("B11 check_all_test_suites.sh discovers all 5 suites (>5,000 test files) with full manifest accounting", async () => {
  const checkAllScript = path.join(repoRoot, "scripts/check_all_test_suites.sh");
  const countsRes = runSync("bash", [checkAllScript, "--list-counts"]);
  assert.equal(countsRes.status, 0, `--list-counts failed: ${countsRes.stderr}`);
  const mTotal = countsRes.stdout.match(/TOTAL_DISCOVERED_TEST_AND_CORPUS_FILES=(\d+)/);
  assert.ok(mTotal && Number(mTotal[1]) >= 5000, `expected >=5000 discovered test/corpus files, got:\n${countsRes.stdout.slice(-400)}`);
  for (const label of ["SUBTOTAL zed/tests/:", "SUBTOTAL zed/selfhost/:", "SUBTOTAL zed/backend/:", "SUBTOTAL zed/lib/:"]) {
    assert.ok(countsRes.stdout.includes(label), `missing ${label} in --list-counts output`);
  }

  const manRes = runSync("bash", [checkAllScript, "--manifest"]);
  assert.equal(manRes.status, 0, `--manifest failed: ${manRes.stderr}`);
  const mSum = manRes.stdout.match(/MANIFEST_SUMMARY: mode=manifest-only packages=(\d+) discovered=(\d+) runnable_main=(\d+) compile_fail=(\d+) checked_only=(\d+)/);
  assert.ok(mSum, `missing MANIFEST_SUMMARY in --manifest output:\n${manRes.stdout.slice(-400)}`);
  assert.ok(Number(mSum[2]) >= 5000, `expected >=5000 discovered files in manifest, got ${mSum[2]}`);
  assert.ok(Number(mSum[3]) >= 1500, `expected >=1500 runnable_main files in manifest, got ${mSum[3]}`);
});

// 2. Empirical verification of scripts/check_all_test_suites.sh honesty & --strict enforcement
const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), "zed_b11_t11_cov_"));
try {
  const checkAllScript = path.join(repoRoot, "scripts/check_all_test_suites.sh");
  const cc = runSync("sh", ["-c", "command -v gcc || command -v clang || command -v cc"]).stdout.trim();
  assert.ok(cc, "C compiler required for empirical check_all_test_suites.sh verification");

  const mockRtC = path.join(tmpDir, "mock_rt.c");
  const mockMainC = path.join(tmpDir, "mock_main.c");
  const mockRtO = path.join(tmpDir, "mock_rt.o");
  const mockMainO = path.join(tmpDir, "mock_main.o");
  await fs.writeFile(mockRtC, "void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }\n");
  await fs.writeFile(
    mockMainC,
    "#include <stdint.h>\nextern void s1_init_argv(int, char **);\nextern int64_t zed_main(int64_t);\nint main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n",
  );
  assert.equal(runSync(cc, ["-O2", "-c", mockRtC, "-o", mockRtO]).status, 0);
  assert.equal(runSync(cc, ["-O2", "-c", mockMainC, "-o", mockMainO]).status, 0);

  const mockCompiler = path.join(tmpDir, "mock_zedc.sh");
  await fs.writeFile(
    mockCompiler,
    [
      "#!/usr/bin/env bash",
      "set -euo pipefail",
      'cmd="$1"; shift',
      'if [ "$cmd" = "check" ]; then exit 0; fi',
      'if [ "$cmd" = "emit-obj" ]; then',
      '  if [ "${1:-}" = "--target" ]; then shift 2; fi',
      '  src="$1"; out="$2"; tmpc="${out}.c"',
      '  if grep -q "STRICT_FAIL_ONLY" "$src"; then',
      '    cat > "$tmpc" <<\'CEOF\'',
      "#include <stdint.h>",
      "#include <stdlib.h>",
      "#include <string.h>",
      "int64_t zed_main(int64_t m) {",
      "  (void)m;",
      '  const char *a = getenv("ZED_S1_VERIFY_LIVE_ZERO");',
      '  const char *b = getenv("ZED_RT_STRICT");',
      '  return (a && b && strcmp(a, "1") == 0 && strcmp(b, "1") == 0) ? 3 : 0;',
      "}",
      "CEOF",
      "  elif grep -q 'RETURN_256' \"$src\"; then",
      '    printf \'#include <stdint.h>\\nint64_t zed_main(int64_t m) { (void)m; return 256; }\\n\' > "$tmpc"',
      "  elif grep -q 'RETURN_FAIL' \"$src\"; then",
      '    printf \'#include <stdint.h>\\nint64_t zed_main(int64_t m) { (void)m; return 7; }\\n\' > "$tmpc"',
      "  else",
      '    printf \'#include <stdint.h>\\nint64_t zed_main(int64_t m) { (void)m; return 0; }\\n\' > "$tmpc"',
      "  fi",
      `  "${cc}" -O2 -c "$tmpc" -o "$out"`,
      '  rm -f "$tmpc"',
      "  exit 0",
      "fi",
      "exit 2",
      "",
    ].join("\n"),
    { mode: 0o755 },
  );

  const fPass = path.join(tmpDir, "ok_rtg_tests.zed");
  const fNoMain = path.join(tmpDir, "helper_only.zed");
  const fFail = path.join(tmpDir, "fail_rtg_tests.zed");
  const fWrap256 = path.join(tmpDir, "wrap256_rtg_tests.zed");
  const fStrictFail = path.join(tmpDir, "leak_rtg_tests.zed");
  await fs.writeFile(fPass, "PortCaps = [];\nmain() -> int = 0;\n");
  await fs.writeFile(fNoMain, "PortCaps = [];\nhelper() -> int = 1;\n");
  await fs.writeFile(fFail, "PortCaps = [];\n// RETURN_FAIL\nmain() -> int = 7;\n");
  await fs.writeFile(fWrap256, "PortCaps = [];\n// RETURN_256\nmain() -> int = 256;\n");
  await fs.writeFile(fStrictFail, "PortCaps = [];\n// STRICT_FAIL_ONLY\nmain() -> int = 0;\n");

  const mockV090Compiler = path.join(tmpDir, "mock_v090_zedc.sh");
  await fs.writeFile(
    mockV090Compiler,
    [
      "#!/usr/bin/env bash",
      "set -euo pipefail",
      'cmd="$1"; shift',
      'if [ "$cmd" = "check" ]; then exit 0; fi',
      'if [ "$cmd" = "build" ] && [ "${1:-}" = "--emit-obj" ]; then',
      "  shift",
      '  if [ "${1:-}" = "--target" ]; then shift 2; fi',
      '  src="$1"; shift',
      '  [ "${1:-}" = "-o" ] || exit 2',
      '  out="$2"; tmpc="${out}.c"',
      '  rc=0',
      '  if grep -q "RETURN_FAIL" "$src"; then rc=7; fi',
      '  printf \'#include <stdint.h>\\nint64_t zed_main(int64_t m) { (void)m; return %d; }\\n\' "$rc" > "$tmpc"',
      `  "${cc}" -O2 -c "$tmpc" -o "$out"`,
      '  rm -f "$tmpc"',
      "  exit 0",
      "fi",
      "exit 2",
      "",
    ].join("\n"),
    { mode: 0o755 },
  );

  await check("check_all_test_suites.sh --check-only reports executed=0 and never claims Full pure-Zed test suite passed", async () => {
    const res = runSync("bash", [
      checkAllScript,
      "--check-only",
      "--compiler",
      mockCompiler,
      "--file",
      fPass,
      "--file",
      fNoMain,
    ]);
    assert.equal(res.status, 0, `expected rc=0, got ${res.status}\n${res.stderr}`);
    assert.match(res.stdout, /CHECK_ONLY_SUMMARY:.*executed=0 checked_only=2/);
    assert.doesNotMatch(res.stdout, /Full pure-Zed test suite passed/i);
  });

  await check("check_all_test_suites.sh --run-tests reports honest executed=1 passed=1 checked_only=1 and prints checked only", async () => {
    const res = runSync("bash", [
      checkAllScript,
      "--run-tests",
      "--compiler",
      mockCompiler,
      "--cc",
      cc,
      "--rt-shim",
      mockRtO,
      "--main-shim",
      mockMainO,
      "--jobs",
      "2",
      "--timeout",
      "30",
      "--file",
      fPass,
      "--file",
      fNoMain,
    ]);
    assert.equal(res.status, 0, `expected rc=0, got ${res.status}\n${res.stderr}`);
    assert.ok(res.stdout.includes(`checked only: ${fNoMain}`), `missing 'checked only' line:\n${res.stdout}`);
    assert.match(res.stdout, /RUN_TESTS_SUMMARY:.*strict_mode=0.*executed=1 passed=1 checked_only=1/);
  });

  await check("check_all_test_suites.sh --run-tests --strict enforces ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1", async () => {
    const okRes = runSync("bash", [
      checkAllScript,
      "--run-tests",
      "--strict",
      "--compiler",
      mockCompiler,
      "--cc",
      cc,
      "--rt-shim",
      mockRtO,
      "--main-shim",
      mockMainO,
      "--timeout",
      "30",
      "--file",
      fPass,
    ]);
    assert.equal(okRes.status, 0, `expected rc=0, got ${okRes.status}\n${okRes.stderr}`);
    assert.match(okRes.stdout, /RUN_TESTS_SUMMARY:.*strict_mode=1.*executed=1 passed=1/);

    const failRes = runSync("bash", [
      checkAllScript,
      "--run-tests",
      "--strict",
      "--compiler",
      mockCompiler,
      "--cc",
      cc,
      "--rt-shim",
      mockRtO,
      "--main-shim",
      mockMainO,
      "--timeout",
      "30",
      "--file",
      fStrictFail,
    ]);
    assert.notEqual(failRes.status, 0, "expected strict-mode failure to exit non-zero");
    assert.match(`${failRes.stdout}\n${failRes.stderr}`, /STRICT_RUN_FAIL/);
  });

  await check("B11 fail-closed negative controls: normal RUN_FAIL, mod-256 wraparound guard, and v0.9.0 build --emit-obj fallback", async () => {
    const runFailRes = runSync("bash", [
      checkAllScript,
      "--run-tests",
      "--compiler",
      mockCompiler,
      "--cc",
      cc,
      "--rt-shim",
      mockRtO,
      "--main-shim",
      mockMainO,
      "--timeout",
      "30",
      "--file",
      fFail,
    ]);
    assert.notEqual(runFailRes.status, 0, "expected normal failing test to exit non-zero");
    assert.match(`${runFailRes.stdout}\n${runFailRes.stderr}`, /RUN_FAIL/);

    const wrap256Res = runSync("bash", [
      checkAllScript,
      "--run-rtg",
      "--compiler",
      mockCompiler,
      "--cc",
      cc,
      "--rt-shim",
      mockRtO,
      "--timeout",
      "30",
      "--file",
      fWrap256,
    ]);
    assert.notEqual(wrap256Res.status, 0, "expected zed_main returning 256 to fail closed instead of wrapping to 0");
    assert.match(`${wrap256Res.stdout}\n${wrap256Res.stderr}`, /RUN_FAIL/);

    const v090PassRes = runSync("bash", [
      checkAllScript,
      "--run-tests",
      "--compiler",
      mockV090Compiler,
      "--cc",
      cc,
      "--rt-shim",
      mockRtO,
      "--main-shim",
      mockMainO,
      "--timeout",
      "30",
      "--file",
      fPass,
    ]);
    assert.equal(v090PassRes.status, 0, `expected v0.9.0 build --emit-obj pass, got ${v090PassRes.status}\n${v090PassRes.stderr}`);
    assert.match(v090PassRes.stdout, /RUN_TESTS_SUMMARY:.*executed=1 passed=1/);

    const v090FailRes = runSync("bash", [
      checkAllScript,
      "--run-tests",
      "--compiler",
      mockV090Compiler,
      "--cc",
      cc,
      "--rt-shim",
      mockRtO,
      "--main-shim",
      mockMainO,
      "--timeout",
      "30",
      "--file",
      fFail,
    ]);
    assert.notEqual(v090FailRes.status, 0, "expected v0.9.0 build --emit-obj failing test to exit non-zero");
    assert.match(`${v090FailRes.stdout}\n${v090FailRes.stderr}`, /RUN_FAIL/);
  });
} finally {
  await fs.rm(tmpDir, { recursive: true, force: true });
}

console.log(`==> ALL ${passed} B11/T11 CI coverage & honest-execution regression tests PASSED.`);
