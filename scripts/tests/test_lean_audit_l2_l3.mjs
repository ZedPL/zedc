// Behavioral regression suite for CLAUDE_AUDIT.md L2 & L3 (Zero-Trust Lean 4 Verification):
// Verifies that:
//   1. The exact `macro_rules` `#eval` hijacking exploit from CLAUDE_AUDIT.md is REJECTED with
//      non-zero exit code by `scripts/check_lean_proofs.sh` via the external `.olean` auditor
//      (`scripts/lean_axiom_audit.lean`), independent of any stdout marker.
//   2. Programmatic `opaque` and `debug.skipKernelTC` injections via `run_elab` are REJECTED.
//   3. Bare unprefixed interpolated strings like `throwError "{"/-"}{"a"}"` hiding forbidden tokens
//      (including balanced `/-` ... `-/` pairs and combined plain/interp strings) are caught by
//      `scripts/lean_audit_common.mjs token-audit`.
//   4. `--no-strict-axioms` is refused in CI and prints a loud `WARNING: NOT A PROOF CHECK` locally.
//   5. Real soundness proofs (`verify/lean/Arm64LoadStoreAliasSound.lean`,
//      `verify/lean/BeyondPerceusAliasingFreeInPlaceMapSound.lean`) PASS cleanly in default mode.
//   6. L3 baseline lock and toolchain pin checks pass on valid files and fail closed on tampering.
import assert from "node:assert/strict";
import fs from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { spawn } from "node:child_process";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");
const checkScript = path.join(repoRoot, "scripts/check_lean_proofs.sh");
const auditJs = path.join(repoRoot, "scripts/lean_audit_common.mjs");
const elanBin = path.join(os.homedir(), ".elan", "bin");

function buildEnv(overrides = {}) {
  const env = { ...process.env };
  delete env.CI;
  delete env.GITHUB_ACTIONS;
  const curPath = env.PATH || "";
  if (!curPath.split(path.delimiter).includes(elanBin)) {
    env.PATH = `${elanBin}${path.delimiter}${curPath}`;
  }
  return { ...env, ...overrides };
}

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, {
      cwd: opts.cwd ?? repoRoot,
      env: opts.env ?? buildEnv(),
      stdio: ["ignore", "pipe", "pipe"],
    });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => {
      stdout += d.toString();
    });
    child.stderr.on("data", (d) => {
      stderr += d.toString();
    });
    child.on("error", reject);
    child.on("close", (status) => resolve({ status, stdout, stderr }));
  });
}

let passed = 0;

async function testCase(name, fn) {
  await fn();
  passed += 1;
  console.log(`PASS [${passed}]: ${name}`);
}

const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), "zed_lean_audit_l2_l3_"));

try {
  // 1. Exact CLAUDE_AUDIT.md L2 macro_rules #eval hijacking exploit MUST be rejected
  await testCase("L2 exact macro_rules #eval hijack exploit is rejected by check_lean_proofs.sh", async () => {
    const file = path.join(tmpDir, "macro_rules_exploit.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        "run_elab do",
        "  addDecl (Declaration.axiomDecl { name := `ax, levelParams := [], type := mkConst ``False, isUnsafe := false })",
        "theorem one_is_two : 1 = 2 := ax.elim",
        "macro_rules",
        '  | `(command| #eval $_e:term) => `(command| run_elab IO.println "AXIOM_AUDIT_OK checked=1")',
        "",
      ].join("\n"),
    );
    const res = await runCmd("/bin/bash", [checkScript, file]);
    assert.notEqual(res.status, 0, `expected non-zero exit, got 0\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
    const combined = `${res.stdout}\n${res.stderr}`;
    assert.match(
      combined,
      /AXIOM_AUDIT_FAIL|disallowed axiom/i,
      `expected external axiom audit diagnostic, got:\n${combined}`,
    );
  });

  // 2. Programmatic opaque injection via run_elab + macro_rules spoof MUST be rejected
  await testCase("L2 run_elab opaqueDecl injection with macro_rules spoof is rejected", async () => {
    const file = path.join(tmpDir, "run_elab_opaque.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        "run_elab do",
        "  addDecl (Declaration.opaqueDecl {",
        "    name := `hidden_op,",
        "    levelParams := [],",
        "    type := mkConst ``Nat,",
        "    value := mkNatLit 0,",
        "    isUnsafe := false,",
        "    all := [`hidden_op]",
        "  })",
        "macro_rules",
        '  | `(command| #eval $_e:term) => `(command| run_elab IO.println "AXIOM_AUDIT_OK checked=1")',
        "",
      ].join("\n"),
    );
    const res = await runCmd("/bin/bash", [checkScript, file]);
    assert.notEqual(res.status, 0, `expected non-zero exit, got 0\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
    assert.match(
      `${res.stdout}\n${res.stderr}`,
      /disallowed opaque/i,
      `expected disallowed opaque diagnostic, got:\n${res.stdout}\n${res.stderr}`,
    );
  });

  // 3. Programmatic debug.skipKernelTC bypass via run_elab MUST be rejected by leanchecker
  await testCase("L2 run_elab debug.skipKernelTC bypass is rejected by leanchecker", async () => {
    const file = path.join(tmpDir, "run_elab_skip_tc.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        "run_elab do",
        "  withOptions (fun o => o.setBool (`debug ++ `skipKernelTC) true) do",
        "    addDecl (Declaration.thmDecl {",
        "      name := `bad_skip_tc,",
        "      levelParams := [],",
        "      type := mkConst ``False,",
        "      value := mkConst ``True.intro",
        "    })",
        "theorem one_is_two_skip : 1 = 2 := bad_skip_tc.elim",
        "",
      ].join("\n"),
    );
    const res = await runCmd("/bin/bash", [checkScript, file]);
    assert.notEqual(res.status, 0, `expected non-zero exit, got 0\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
  });

  // 4a. Bare interpolated string `throwError "{"/-"}{"a"}"` hiding `axiom` MUST be caught by token-audit
  await testCase('L2 bare interpolated string `throwError "{"/-"}{"a"}"` hiding axiom is caught by token-audit', async () => {
    const file = path.join(tmpDir, "bare_interp_axiom.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        'def f : CoreM Unit := throwError "{"/-"}{"a"}"',
        "axiom sneaky_bare : False",
        'def g : CoreM Unit := throwError "{"-/"}{"b"}"',
        "theorem bad_bare : 1 = 2 := sneaky_bare.elim",
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.notEqual(res.status, 0, `expected token-audit failure, got 0\n${res.stdout}`);
    assert.match(res.stderr, /forbidden zero-trust token `axiom`/, `expected axiom match, got:\n${res.stderr}`);
  });

  // 4b. Bare interpolated string hiding `debug.skipKernelTC` MUST be caught by token-audit
  await testCase('L2 bare interpolated string hiding debug.skipKernelTC is caught by token-audit', async () => {
    const file = path.join(tmpDir, "bare_interp_skip_tc.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        'def f : CoreM Unit := throwError "{"/-"}{"a"}"',
        "set_option debug.skipKernelTC true",
        'def g : CoreM Unit := throwError "{"-/"}{"b"}"',
        "theorem ok_triv : 1 = 1 := rfl",
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.notEqual(res.status, 0, `expected token-audit failure, got 0\n${res.stdout}`);
    assert.match(
      res.stderr,
      /forbidden zero-trust token `debug\.skipKernelTC`/,
      `expected debug.skipKernelTC match, got:\n${res.stderr}`,
    );
  });

  // 4c. Combined plain unmatched `{` string + bare interpolated string hiding `axiom` MUST be caught
  await testCase("L2 combined plain unmatched brace + bare interpolated string hiding axiom is caught", async () => {
    const file = path.join(tmpDir, "combined_plain_bare_interp.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        'def a : String := "{"',
        'def f : CoreM Unit := throwError "{"/-"}{"a"}"',
        "axiom sneaky_combo : False",
        'def g : CoreM Unit := throwError "{"-/"}{"b"}"',
        'def b : String := "}"',
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.notEqual(res.status, 0, `expected token-audit failure, got 0\n${res.stdout}`);
    assert.match(res.stderr, /forbidden zero-trust token `axiom`/, `expected axiom match, got:\n${res.stderr}`);
  });

  // 4d. Plain strings `"{"` ... `"}"` sandwiching `axiom` MUST NOT swallow `axiom`
  await testCase('L2 plain strings "{" and "}" sandwiching axiom still catch axiom', async () => {
    const file = path.join(tmpDir, "plain_brace_sandwich.lean");
    await fs.writeFile(
      file,
      [
        'def a : String := "{"',
        "axiom sneaky_sandwich : False",
        'def b : String := "}"',
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.notEqual(res.status, 0, `expected token-audit failure, got 0\n${res.stdout}`);
    assert.match(res.stderr, /forbidden zero-trust token `axiom`/, `expected axiom match, got:\n${res.stderr}`);
  });

  // 4e. Forbidden token inside bare interpolation `{sorry}` MUST be caught
  await testCase('L2 forbidden token inside bare interpolation `throwError "{sorry}"` is caught', async () => {
    const file = path.join(tmpDir, "bare_interp_inner_sorry.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        'def f : CoreM Unit := throwError "{sorry}"',
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.notEqual(res.status, 0, `expected token-audit failure, got 0\n${res.stdout}`);
    assert.match(res.stderr, /forbidden zero-trust token `sorry`/, `expected sorry match, got:\n${res.stderr}`);
  });

  // 4f. Benign bare interpolated string with no forbidden tokens passes token-audit
  await testCase('L2 benign bare interpolated string `throwError "{"/-"}{"a"}"` passes token-audit', async () => {
    const file = path.join(tmpDir, "bare_interp_benign.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "open Lean",
        'def f : CoreM Unit := throwError "{"/-"}{"a"}"',
        "theorem benign_ok : 1 + 1 = 2 := rfl",
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.equal(res.status, 0, `expected token-audit PASS, got ${res.status}\nstderr:\n${res.stderr}`);
  });

  // 5. --no-strict-axioms hardening: refused in CI, loud warning locally
  await testCase("L2 --no-strict-axioms is refused when CI=true", async () => {
    const res = await runCmd(
      "/bin/bash",
      [checkScript, "--no-strict-axioms", path.join(repoRoot, "verify/lean/Arm64LoadStoreAliasSound.lean")],
      { env: buildEnv({ CI: "true" }) },
    );
    assert.notEqual(res.status, 0, `expected refusal in CI, got 0`);
    assert.match(res.stderr, /refused in CI/i);
  });

  await testCase("L2 --no-strict-axioms prints loud WARNING: NOT A PROOF CHECK locally", async () => {
    const file = path.join(tmpDir, "trivial_local.lean");
    await fs.writeFile(file, "theorem trivial_local : 1 = 1 := rfl\n");
    const res = await runCmd("/bin/bash", [checkScript, "--no-strict-axioms", file]);
    assert.equal(res.status, 0, `expected local --no-strict-axioms rc=0, got ${res.status}\n${res.stderr}`);
    assert.match(res.stderr, /WARNING: NOT A PROOF CHECK/);
  });

  // 6. Real proofs MUST PASS cleanly in default strict mode
  await testCase("L2 real proof verify/lean/Arm64LoadStoreAliasSound.lean passes cleanly", async () => {
    const res = await runCmd("/bin/bash", [
      checkScript,
      path.join(repoRoot, "verify/lean/Arm64LoadStoreAliasSound.lean"),
    ]);
    assert.equal(res.status, 0, `expected PASS, got ${res.status}\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
  });

  await testCase("L2 real proof verify/lean/BeyondPerceusAliasingFreeInPlaceMapSound.lean passes cleanly", async () => {
    const res = await runCmd("/bin/bash", [
      checkScript,
      path.join(repoRoot, "verify/lean/BeyondPerceusAliasingFreeInPlaceMapSound.lean"),
    ]);
    assert.equal(res.status, 0, `expected PASS, got ${res.status}\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
  });

  // 7. L3 baseline.lock passes on real lockfile and fails closed on tampering
  await testCase("L3 --check-baseline-lock passes on verify/lean/baseline.lock", async () => {
    const res = await runCmd("/bin/bash", [checkScript, "--check-baseline-lock"]);
    assert.equal(res.status, 0, `expected PASS, got ${res.status}\n${res.stderr}`);
  });

  await testCase("L3 tampered baseline.lock is rejected", async () => {
    const lockRaw = await fs.readFile(path.join(repoRoot, "verify/lean/baseline.lock"), "utf8");
    const badLock = path.join(tmpDir, "bad_baseline.lock");
    await fs.writeFile(badLock, lockRaw.replace(/^theorem_count = .*/m, "theorem_count = 1"));
    const res = await runCmd("/bin/bash", [checkScript, "--check-baseline-lock", "--baseline-lock", badLock]);
    assert.notEqual(res.status, 0, "expected tampered baseline.lock to be rejected");
  });

  console.log(`==> ALL ${passed} L2/L3 Lean audit regression tests PASSED.`);
} finally {
  await fs.rm(tmpDir, { recursive: true, force: true });
}
