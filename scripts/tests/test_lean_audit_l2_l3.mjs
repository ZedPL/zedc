// Behavioral regression suite for CLAUDE_AUDIT.md L2, L3 & T11 (Zero-Trust Lean 4 Verification):
// Verifies that:
//   1. The exact `macro_rules` `#eval` hijacking exploit from CLAUDE_AUDIT.md is REJECTED with
//      non-zero exit code by the external `.olean` auditor (`scripts/lean_axiom_audit.lean`)
//      when compiled directly, independent of any stdout marker or front-end token scan.
//   2. Programmatic `opaque` injection via `run_elab` + `macro_rules` spoof is REJECTED by
//      `scripts/lean_axiom_audit.lean`.
//   3. Programmatic `debug.skipKernelTC` bypass via `run_elab` is REJECTED by `leanchecker`.
//   3b. `scripts/check_lean_proofs.sh` explicitly refuses `import` upfront via `token-audit`
//       (defense-in-depth before Lean compilation).
//   4. Bare unprefixed interpolated strings like `throwError "{"/-"}{"a"}"` hiding forbidden tokens
//      (including balanced `/-` ... `-/` pairs and combined plain/interp strings) are caught by
//      `scripts/lean_audit_common.mjs token-audit`.
//   5. `--no-strict-axioms` is refused in CI and prints a loud `WARNING: NOT A PROOF CHECK` locally.
//   6. Real soundness proofs (`verify/lean/Arm64LoadStoreAliasSound.lean`,
//      `verify/lean/BeyondPerceusAliasingFreeInPlaceMapSound.lean`) PASS cleanly in default mode.
//   7. L3 baseline lock and toolchain pin checks pass on valid files and fail closed on tampering.
import assert from "node:assert/strict";
import fsSync from "node:fs";
import fs from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { spawn } from "node:child_process";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");
const checkScript = path.join(repoRoot, "scripts/check_lean_proofs.sh");
const auditJs = path.join(repoRoot, "scripts/lean_audit_common.mjs");
const axiomAuditLean = path.join(repoRoot, "scripts/lean_axiom_audit.lean");
const elanBin = path.join(os.homedir(), ".elan", "bin");

function buildEnv(overrides = {}) {
  const env = { ...process.env };
  delete env.CI;
  delete env.GITHUB_ACTIONS;
  const curPath = env.PATH || "";
  if (fsSync.existsSync(elanBin) && !curPath.split(path.delimiter).includes(elanBin)) {
    env.PATH = `${elanBin}${path.delimiter}${curPath}`;
  }
  // Mirror scripts/check_lean_proofs.sh: when HOME is an isolated profile without
  // ~/.elan/toolchains but `lean` is already on PATH, point ELAN_HOME at that install.
  if (!env.ELAN_HOME && !fsSync.existsSync(path.join(os.homedir(), ".elan", "toolchains"))) {
    const leanExe = process.platform === "win32" ? "lean.exe" : "lean";
    for (const dir of (env.PATH || "").split(path.delimiter)) {
      if (!dir) continue;
      if (fsSync.existsSync(path.join(dir, leanExe))) {
        const candidate = path.resolve(dir, "..");
        if (fsSync.existsSync(path.join(candidate, "toolchains"))) {
          env.ELAN_HOME = candidate;
          break;
        }
      }
    }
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

async function getLeanLibdir() {
  const res = await runCmd("lean", ["--print-libdir"]);
  assert.equal(res.status, 0, `lean --print-libdir failed: ${res.stderr}`);
  return res.stdout.trim();
}

async function compileToOlean(subName, sourceLines, leanLibdir) {
  const subDir = path.join(tmpDir, subName);
  await fs.mkdir(subDir, { recursive: true });
  const leanFile = path.join(subDir, "ZedAudit.lean");
  const oleanFile = path.join(subDir, "ZedAudit.olean");
  await fs.writeFile(leanFile, sourceLines.join("\n"));
  const res = await runCmd("lean", [
    "--trust=0",
    "-DwarningAsError=true",
    "-R",
    subDir,
    "-o",
    oleanFile,
    leanFile,
  ]);
  assert.equal(
    res.status,
    0,
    `expected exploit fixture ${subName} to compile to .olean for downstream audit test, got rc=${res.status}\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`,
  );
  return {
    subDir,
    leanFile,
    oleanFile,
    leanPath: `${subDir}${path.delimiter}${leanLibdir}`,
  };
}

try {
  const leanLibdir = await getLeanLibdir();

  // 1. Exact CLAUDE_AUDIT.md L2 macro_rules #eval hijacking exploit MUST be rejected
  //    by the external .olean auditor (called directly past token-audit for defense-in-depth).
  await testCase("L2 exact macro_rules #eval hijack exploit is rejected by external .olean axiom auditor", async () => {
    const { leanPath } = await compileToOlean(
      "case1_macro_rules",
      [
        "import Lean",
        "open Lean",
        "run_elab do",
        "  addDecl (Declaration.axiomDecl { name := `ax, levelParams := [], type := mkConst ``False, isUnsafe := false })",
        "theorem one_is_two : 1 = 2 := ax.elim",
        "macro_rules",
        '  | `(command| #eval $_e:term) => `(command| run_elab IO.println "AXIOM_AUDIT_OK checked=1")',
        "",
      ],
      leanLibdir,
    );
    const res = await runCmd("lean", ["--run", axiomAuditLean, "ZedAudit"], {
      env: buildEnv({ LEAN_PATH: leanPath }),
    });
    assert.notEqual(res.status, 0, `expected non-zero exit, got 0\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
    const combined = `${res.stdout}\n${res.stderr}`;
    assert.match(
      combined,
      /AXIOM_AUDIT_FAIL[\s\S]*disallowed axiom[\s\S]*`ax`/i,
      `expected external axiom audit diagnostic naming disallowed axiom ax, got:\n${combined}`,
    );
  });

  // 2. Programmatic opaque injection via run_elab + macro_rules spoof MUST be rejected
  //    by the external .olean auditor directly.
  await testCase("L2 run_elab opaqueDecl injection with macro_rules spoof is rejected by external .olean auditor", async () => {
    const { leanPath } = await compileToOlean(
      "case2_opaque",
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
      ],
      leanLibdir,
    );
    const res = await runCmd("lean", ["--run", axiomAuditLean, "ZedAudit"], {
      env: buildEnv({ LEAN_PATH: leanPath }),
    });
    assert.notEqual(res.status, 0, `expected non-zero exit, got 0\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
    assert.match(
      `${res.stdout}\n${res.stderr}`,
      /AXIOM_AUDIT_FAIL[\s\S]*disallowed opaque[\s\S]*`hidden_op`/i,
      `expected disallowed opaque diagnostic naming hidden_op, got:\n${res.stdout}\n${res.stderr}`,
    );
  });

  // 3. Programmatic debug.skipKernelTC bypass via run_elab MUST be rejected by leanchecker directly.
  await testCase("L2 run_elab debug.skipKernelTC bypass is rejected by leanchecker", async () => {
    const { leanPath } = await compileToOlean(
      "case3_skip_tc",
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
      ],
      leanLibdir,
    );
    const res = await runCmd("leanchecker", ["ZedAudit"], {
      env: buildEnv({ LEAN_PATH: leanPath }),
    });
    assert.notEqual(res.status, 0, `expected leanchecker non-zero exit, got 0\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
    const combined = `${res.stdout}\n${res.stderr}`;
    assert.match(
      combined,
      /bad_skip_tc[\s\S]*type mismatch|type mismatch[\s\S]*bad_skip_tc/i,
      `expected leanchecker kernel type mismatch diagnostic for bad_skip_tc, got:\n${combined}`,
    );
  });

  // 3b. Explicit T11 gate: check_lean_proofs.sh MUST refuse `import` upfront via token-audit.
  await testCase("L2/T11 check_lean_proofs.sh explicitly refuses `import` via token-audit", async () => {
    const file = path.join(tmpDir, "forbid_import.lean");
    await fs.writeFile(
      file,
      [
        "import Lean",
        "theorem trivial_with_import : 1 = 1 := rfl",
        "",
      ].join("\n"),
    );
    const res = await runCmd("/bin/bash", [checkScript, file]);
    assert.notEqual(res.status, 0, `expected non-zero exit for import, got 0\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
    const combined = `${res.stdout}\n${res.stderr}`;
    assert.match(
      combined,
      /forbidden zero-trust token `import`/,
      `expected explicit import refusal diagnostic, got:\n${combined}`,
    );
  });

  // 4a. Bare interpolated string `throwError "{"/-"}{"a"}"` hiding `axiom` MUST be caught by token-audit
  await testCase('L2 bare interpolated string `throwError "{"/-"}{"a"}"` hiding axiom is caught by token-audit', async () => {
    const file = path.join(tmpDir, "bare_interp_axiom.lean");
    await fs.writeFile(
      file,
      [
        'def f : Unit := throwError "{"/-"}{"a"}"',
        "axiom sneaky_bare : False",
        'def g : Unit := throwError "{"-/"}{"b"}"',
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
        'def f : Unit := throwError "{"/-"}{"a"}"',
        "set_option debug.skipKernelTC true",
        'def g : Unit := throwError "{"-/"}{"b"}"',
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
        'def a : String := "{"',
        'def f : Unit := throwError "{"/-"}{"a"}"',
        "axiom sneaky_combo : False",
        'def g : Unit := throwError "{"-/"}{"b"}"',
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
        'def f : Unit := throwError "{sorry}"',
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
        'def f : Unit := throwError "{"/-"}{"a"}"',
        "theorem benign_ok : 1 + 1 = 2 := rfl",
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.equal(res.status, 0, `expected token-audit PASS, got ${res.status}\nstderr:\n${res.stderr}`);
  });

  // 4g. L128: subtype bar `//-`, non-ASCII & non-BMP char literals, unprefixed `println!` / multiline
  //     `dbg_trace` sandwiched inside `"{ /-"` ... `"-/ }"`, import allowlist (`Init` vs `Lean`/`all`),
  //     and L141/L142 deep nesting + linear time on repeated `{"`.
  await testCase("L128(a) subtype bar `//-` cannot open a block comment to hide debug.skipKernelTC", async () => {
    const file = path.join(tmpDir, "l128_subtype_slash_dash.lean");
    await fs.writeFile(
      file,
      [
        "def T := {x : Int //-x = 1}",
        "set_option debug.skipKernelTC true",
        "-- -/",
        "theorem ok_after_subtype : 1 = 1 := rfl",
        "",
      ].join("\n"),
    );
    const res = await runCmd("node", [auditJs, "token-audit", file]);
    assert.notEqual(res.status, 0, `expected token-audit failure for //- bypass, got 0`);
    assert.match(res.stderr, /forbidden zero-trust token `debug\.skipKernelTC`/);
  });

  await testCase("L128(b) non-ASCII and non-BMP char literals next to '\"' cannot open a string to hide axiom", async () => {
    for (const [label, ch] of [["alpha", "α"], ["emoji", "😀"]]) {
      const file = path.join(tmpDir, `l128_char_${label}.lean`);
      await fs.writeFile(
        file,
        [
          `def cs1 := ['${ch}','"']`,
          "axiom hidden_char_ax : False",
          `def cs2 := ['"','${ch}']`,
          "",
        ].join("\n"),
      );
      const res = await runCmd("node", [auditJs, "token-audit", file]);
      assert.notEqual(res.status, 0, `expected token-audit failure for ${label} char literal, got 0`);
      assert.match(res.stderr, /forbidden zero-trust token `axiom`/);
    }
  });

  await testCase("L128(c) bare println!/dbg_trace interpolation caught even when sandwiched between '\"{ /-\"' and '\"-/ }\"'", async () => {
    const cases = [
      [
        "println_sandwich.lean",
        [
          'def a : String := "{ /-"',
          'def hidden : IO Unit := println! "{(sorry : Nat)}"',
          'def b : String := "-/ }"',
          "",
        ],
      ],
      [
        "dbg_trace_multiline_sandwich.lean",
        [
          'def a : String := "{ /-"',
          "def h (n : Nat) : Nat :=",
          "  dbg_trace",
          '    "{(sorry : Nat)}"; n',
          'def b : String := "-/ }"',
          "",
        ],
      ],
    ];
    for (const [fname, lines] of cases) {
      const file = path.join(tmpDir, fname);
      await fs.writeFile(file, lines.join("\n"));
      const res = await runCmd("node", [auditJs, "token-audit", file]);
      assert.notEqual(res.status, 0, `expected token-audit failure for ${fname}, got 0`);
      assert.match(res.stderr, /forbidden zero-trust token `sorry`/);
    }
  });

  await testCase("L128 import allowlist accepts literal `import Init` and rejects `import Lean`, `import «Lean»`, `import all`, `meta import Init`", async () => {
    const okFile = path.join(tmpDir, "l128_import_init_ok.lean");
    await fs.writeFile(okFile, "import Init\ntheorem init_ok : 1 = 1 := rfl\n");
    const okRes = await runCmd("node", [auditJs, "token-audit", okFile]);
    assert.equal(okRes.status, 0, `expected import Init PASS, got rc=${okRes.status}\n${okRes.stderr}`);

    for (const [name, src] of [
      ["lean", "import Lean\ntheorem t : 1 = 1 := rfl\n"],
      ["guil_lean", "import «Lean»\ntheorem t : 1 = 1 := rfl\n"],
      ["guil_init", "import «Init»\ntheorem t : 1 = 1 := rfl\n"],
      ["all", "import all Init\ntheorem t : 1 = 1 := rfl\n"],
      ["meta_init", "meta import Init\ntheorem t : 1 = 1 := rfl\n"],
    ]) {
      const badFile = path.join(tmpDir, `l128_import_bad_${name}.lean`);
      await fs.writeFile(badFile, src);
      const badRes = await runCmd("node", [auditJs, "token-audit", badFile]);
      assert.notEqual(badRes.status, 0, `expected refusal for import case ${name}, got 0`);
      assert.match(badRes.stderr, /forbidden zero-trust token `import/);
    }
  });

  await testCase("L128/L141/L142 deep interpolated nesting catches sorry and repeated `{\"` runs in linear time", async () => {
    const deepFile = path.join(tmpDir, "l141_deep_interp.lean");
    await fs.writeFile(deepFile, 'def s := ' + 's!"{' .repeat(1500) + "(sorry : Nat)" + '}"'.repeat(1500) + "\n");
    const deepRes = await runCmd("node", [auditJs, "token-audit", deepFile]);
    assert.notEqual(deepRes.status, 0, "expected sorry caught at 1500 nesting depth");
    assert.match(deepRes.stderr, /forbidden zero-trust token `sorry`/);

    const expFile = path.join(tmpDir, "l142_linear_open_quotes.lean");
    await fs.writeFile(expFile, 'def s := "' + '{"'.repeat(3000) + '"\n');
    const t0 = Date.now();
    const expRes = await runCmd("node", [auditJs, "token-audit", expFile]);
    const elapsedMs = Date.now() - t0;
    assert.equal(expRes.status, 0, `expected clean PASS on repeated '{"', got rc=${expRes.status}\n${expRes.stderr}`);
    assert.ok(elapsedMs < 3000, `expected linear time (<3s) on 3000x '{"', took ${elapsedMs}ms`);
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

  await testCase("L3 module table must match its recorded count and digest", async () => {
    const raw = await fs.readFile(path.join(repoRoot, "verify/lean/baseline.lock"), "utf8");
    const [entry] = raw.match(/^module\..*$/m);
    const file = path.join(tmpDir, "inconsistent_modules.lock");
    for (const content of [raw.replace(entry, ""), raw + "\n" + entry, raw.replace(entry, entry + "0")]) {
      await fs.writeFile(file, content);
      const result = await runCmd("/bin/bash", [checkScript, "--check-baseline-lock", "--baseline-lock", file]);
      assert.notEqual(result.status, 0);
      assert.match(result.stderr, /inconsistent module table|repeated baseline key/);
    }
  });

  await testCase("L3 tampered baseline.lock is rejected", async () => {
    const lockRaw = await fs.readFile(path.join(repoRoot, "verify/lean/baseline.lock"), "utf8");
    const badLock = path.join(tmpDir, "bad_baseline.lock");
    await fs.writeFile(badLock, lockRaw.replace(/^theorem_count = .*/m, "theorem_count = 1"));
    const res = await runCmd("/bin/bash", [checkScript, "--check-baseline-lock", "--baseline-lock", badLock]);
    assert.notEqual(res.status, 0, "expected tampered baseline.lock to be rejected");
    assert.match(
      `${res.stdout}\n${res.stderr}`,
      /baseline lock mismatch[\s\S]*theorem_count/i,
      `expected baseline lock theorem_count mismatch diagnostic, got:\n${res.stdout}\n${res.stderr}`,
    );
  });

  console.log(`==> ALL ${passed} L2/L3 Lean audit regression tests PASSED.`);
} finally {
  await fs.rm(tmpDir, { recursive: true, force: true });
}
