#!/usr/bin/env node
// Empirical verification suite for CI Supply-Chain, Triggers, Deduplication,
// Attestation Guidance, Node 24 Migration, and R5 Version Injection:
// CLAUDE_AUDIT.md P7, P8, P12, P14, and R5.
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fsp from "node:fs/promises";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { execFileSync, spawn } from "node:child_process";
import { fileURLToPath } from "node:url";

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, {
      cwd: opts.cwd,
      env: opts.env,
      stdio: ["ignore", "pipe", "pipe"],
    });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => { stdout += d.toString(); });
    child.stderr.on("data", (d) => { stderr += d.toString(); });
    child.on("error", reject);
    child.on("close", (status, signal) => resolve({ status, signal, stdout, stderr }));
  });
}

function sha256Hex(buf) {
  return crypto.createHash("sha256").update(buf).digest("hex");
}

async function withServer(handler, fn) {
  const server = http.createServer(handler);
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address();
  const baseUrl = `http://127.0.0.1:${port}`;
  try {
    return await fn(baseUrl);
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
}

function parseYamlViaPython(filePath) {
  const out = execFileSync(
    "ruby",
    [
      "-ryaml",
      "-rjson",
      "-e",
      "puts JSON.generate(YAML.safe_load(File.read(ARGV[0], encoding: 'utf-8'), aliases: true))",
      filePath,
    ],
    { encoding: "utf8" },
  );
  return JSON.parse(out);
}

// ============================================================================
// 1. P7: Every .github/workflows/*.yml parses as valid YAML, pins ALL external
//    actions to 40-char commit SHAs, enables Node 24, and bans @latest / pipes
// ============================================================================
const workflowsDir = path.join(repoRoot, ".github/workflows");
const workflowFiles = (await fsp.readdir(workflowsDir))
  .filter((f) => f.endsWith(".yml") || f.endsWith(".yaml"))
  .sort();

const expectedWorkflows = [
  "ci.yml",
  "cross-os-isa-syscalls.yml",
  "deploy-docs-firebase.yml",
  "firebase-hosting-pull-request.yml",
  "publish-single-channel.yml",
  "publish-vscode-extension.yml",
  "release.yml",
];
for (const wf of expectedWorkflows) {
  assert.ok(workflowFiles.includes(wf), `missing expected workflow: ${wf}`);
}

const parsedWorkflows = new Map();
const rawWorkflows = new Map();

const pinnedActionRe = /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+(?:\/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}$/;

for (const wfFile of workflowFiles) {
  const fullPath = path.join(workflowsDir, wfFile);
  const raw = await fsp.readFile(fullPath, "utf8");
  const doc = parseYamlViaPython(fullPath);
  assert.ok(doc && typeof doc === "object" && doc.jobs, `invalid workflow YAML structure: ${wfFile}`);
  parsedWorkflows.set(wfFile, doc);
  rawWorkflows.set(wfFile, raw);

  // Node 24 enforcement on every workflow
  assert.equal(
    String(doc.env?.FORCE_JAVASCRIPT_ACTIONS_TO_NODE24 ?? ""),
    "true",
    `P7/Node24: ${wfFile} must set env.FORCE_JAVASCRIPT_ACTIONS_TO_NODE24: "true"`,
  );

  // Zero @latest npm tool installs
  assert.ok(
    !/@latest\b/.test(raw),
    `P7: ${wfFile} must not reference @latest packages`,
  );
  assert.ok(
    !/npm\s+install\s+-g\s+npm@12(?:\s|$)/.test(raw),
    `P7: ${wfFile} must not install floating npm@12`,
  );
  assert.ok(
    !/pip3?\s+install[^\n]*\bcopr-cli(?:\s|$)/.test(raw),
    `P7: ${wfFile} must pin exact copr-cli==version`,
  );
  assert.ok(
    !/curl[^\n]*(?:nfpm|wasmtime)[^\n]*\|/.test(raw.replace(/\\\n/g, " ")),
    `P7: ${wfFile} must not pipe unverified nfpm/wasmtime downloads directly into tar`,
  );

  for (const [jobName, job] of Object.entries(doc.jobs)) {
    if (typeof job.uses === "string" && !job.uses.startsWith("./")) {
      assert.match(
        job.uses,
        pinnedActionRe,
        `P7: ${wfFile} job ${jobName} uses unpinned action: ${job.uses}`,
      );
    }
    for (const step of job.steps || []) {
      if (typeof step.uses === "string" && !step.uses.startsWith("./")) {
        assert.match(
          step.uses,
          pinnedActionRe,
          `P7: ${wfFile} job ${jobName} step uses unpinned action: ${step.uses}`,
        );
        if (step.uses.startsWith("actions/setup-node@")) {
          assert.equal(
            String(step.with?.["node-version"] ?? ""),
            "24",
            `P7/Node24: ${wfFile} job ${jobName} setup-node must use node-version: "24"`,
          );
        }
      }
    }
  }
}
console.log(`PASS: P7 YAML parsing, 40-char SHA pinning & Node 24 across all ${workflowFiles.length} workflows`);

// ============================================================================
// 2. P7: Lockfile-pinned @vscode/vsce & ovsx + empirical install_pinned_tool.sh
//    checksum verification (valid succeeds, tampered fails closed)
// ============================================================================
{
  const toolsDir = path.join(repoRoot, "packaging/vscode-publish-tools");
  const pkgJson = JSON.parse(await fsp.readFile(path.join(toolsDir, "package.json"), "utf8"));
  const lockJson = JSON.parse(await fsp.readFile(path.join(toolsDir, "package-lock.json"), "utf8"));

  const exactSemver = /^\d+\.\d+\.\d+$/;
  assert.match(pkgJson.devDependencies["@vscode/vsce"] || "", exactSemver, "P7: @vscode/vsce must be exact semver");
  assert.match(pkgJson.devDependencies.ovsx || "", exactSemver, "P7: ovsx must be exact semver");
  assert.equal(
    lockJson.packages?.["node_modules/@vscode/vsce"]?.version,
    pkgJson.devDependencies["@vscode/vsce"],
    "P7: package-lock.json must lock exact @vscode/vsce version",
  );
  assert.equal(
    lockJson.packages?.["node_modules/ovsx"]?.version,
    pkgJson.devDependencies.ovsx,
    "P7: package-lock.json must lock exact ovsx version",
  );
  assert.ok(
    (lockJson.packages?.["node_modules/@vscode/vsce"]?.integrity || "").startsWith("sha512-"),
    "P7: package-lock.json must record sha512 integrity for @vscode/vsce",
  );
  assert.ok(
    (lockJson.packages?.["node_modules/ovsx"]?.integrity || "").startsWith("sha512-"),
    "P7: package-lock.json must record sha512 integrity for ovsx",
  );

  const vscodeRaw = rawWorkflows.get("publish-vscode-extension.yml");
  assert.ok(
    vscodeRaw.includes("npm --prefix packaging/vscode-publish-tools ci --ignore-scripts"),
    "P7: publish-vscode-extension.yml must install vsce/ovsx via lockfile npm ci --ignore-scripts",
  );
  assert.ok(
    vscodeRaw.includes("zed/selfhost/zedc/version_info.zed") && vscodeRaw.includes("ZED_TOOL_VERSION"),
    "R5: publish-vscode-extension.yml must read ZED_TOOL_VERSION from version_info.zed",
  );

  // Empirical HTTP test of packaging/scripts/install_pinned_tool.sh for nfpm + wasmtime
  const installerScript = path.join(repoRoot, "packaging/scripts/install_pinned_tool.sh");
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p7-tool-"));
  try {
    const nfpmSrc = path.join(tmpDir, "nfpm_src");
    await fsp.mkdir(nfpmSrc, { recursive: true });
    await fsp.writeFile(path.join(nfpmSrc, "nfpm"), '#!/usr/bin/env sh\necho "nfpm 2.41.1-mock"\n', { mode: 0o755 });
    const nfpmTgzPath = path.join(tmpDir, "nfpm_2.41.1_Linux_x86_64.tar.gz");
    execFileSync("tar", ["-czf", nfpmTgzPath, "-C", nfpmSrc, "nfpm"]);
    const nfpmBytes = await fsp.readFile(nfpmTgzPath);
    const nfpmSha = sha256Hex(nfpmBytes);

    const wasmSrc = path.join(tmpDir, "wasm_src/wasmtime-v50.0.1-x86_64-linux");
    await fsp.mkdir(wasmSrc, { recursive: true });
    await fsp.writeFile(path.join(wasmSrc, "wasmtime"), '#!/usr/bin/env sh\necho "wasmtime 50.0.1-mock"\n', { mode: 0o755 });
    const wasmTxzPath = path.join(tmpDir, "wasmtime-v50.0.1-x86_64-linux.tar.xz");
    execFileSync("tar", ["-cJf", wasmTxzPath, "-C", path.join(tmpDir, "wasm_src"), "wasmtime-v50.0.1-x86_64-linux"]);
    const wasmBytes = await fsp.readFile(wasmTxzPath);
    const wasmSha = sha256Hex(wasmBytes);

    const tamperedNfpm = Buffer.from(nfpmBytes);
    tamperedNfpm[tamperedNfpm.length - 1] ^= 0xff;

    await withServer((req, res) => {
      if (req.url === "/good/nfpm_2.41.1_Linux_x86_64.tar.gz") {
        res.writeHead(200);
        res.end(nfpmBytes);
      } else if (req.url === "/bad/nfpm_2.41.1_Linux_x86_64.tar.gz") {
        res.writeHead(200);
        res.end(tamperedNfpm);
      } else if (req.url === "/good/wasmtime-v50.0.1-x86_64-linux.tar.xz") {
        res.writeHead(200);
        res.end(wasmBytes);
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      const okOut = path.join(tmpDir, "ok_bin");
      const rNfpm = await runCmd("bash", [
        installerScript,
        "nfpm",
        "--out-dir", okOut,
        "--version", "2.41.1",
        "--sha256", nfpmSha,
        "--base-url", `${baseUrl}/good`,
      ]);
      assert.equal(rNfpm.status, 0, `nfpm install failed: ${rNfpm.stderr}`);
      assert.equal(execFileSync(path.join(okOut, "nfpm"), [], { encoding: "utf8" }).trim(), "nfpm 2.41.1-mock");

      const rWasm = await runCmd("bash", [
        installerScript,
        "wasmtime",
        "--out-dir", okOut,
        "--version", "v50.0.1",
        "--sha256", wasmSha,
        "--base-url", `${baseUrl}/good`,
      ]);
      assert.equal(rWasm.status, 0, `wasmtime install failed: ${rWasm.stderr}`);
      assert.equal(execFileSync(path.join(okOut, "wasmtime"), [], { encoding: "utf8" }).trim(), "wasmtime 50.0.1-mock");

      // Tampered tarball MUST fail closed and leave badOut empty
      const badOut = path.join(tmpDir, "bad_bin");
      const rBad = await runCmd("bash", [
        installerScript,
        "nfpm",
        "--out-dir", badOut,
        "--version", "2.41.1",
        "--sha256", nfpmSha,
        "--base-url", `${baseUrl}/bad`,
      ]);
      assert.notEqual(rBad.status, 0, "P7: tampered nfpm archive must be rejected");
      assert.ok(rBad.stderr.includes("SHA-256 mismatch"), `expected SHA-256 mismatch diagnostic, got: ${rBad.stderr}`);
      await assert.rejects(() => fsp.access(path.join(badOut, "nfpm")), "tampered nfpm must never be installed");

      // Custom version without --sha256 MUST fail closed
      const rNoSha = await runCmd("bash", [installerScript, "nfpm", "--out-dir", badOut, "--version", "9.9.9"]);
      assert.notEqual(rNoSha.status, 0, "P7: custom tool version without --sha256 must fail closed");
    });
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: P7 lockfile-pinned vsce/ovsx & SHA-256 verified nfpm/wasmtime installer");
}

// ============================================================================
// 3. P8: CI path filters & trigger coverage across ci.yml,
//    cross-os-isa-syscalls.yml, and docs deploy workflows
// ============================================================================
{
  const ciYaml = parsedWorkflows.get("ci.yml");
  const ciOn = ciYaml.on || ciYaml.true;
  assert.ok(ciOn?.push?.branches?.includes("main"), "P8: ci.yml must trigger on push to main");
  assert.ok("pull_request" in ciOn, "P8: ci.yml must trigger on pull_request");
  assert.equal(ciOn?.push?.paths, undefined, "P8: ci.yml must not filter out verify/lean, packaging, scripts, or backends on push");
  assert.equal(ciOn?.pull_request?.paths, undefined, "P8: ci.yml must not filter out verify/lean, packaging, scripts, or backends on PR");
  assert.ok(ciYaml.jobs["pure-zed-bootstrap"], "P8: ci.yml must run pure-zed-bootstrap");
  assert.ok(ciYaml.jobs.lean, "P8: ci.yml must run lean proofs");
  assert.ok(ciYaml.jobs["packaging-and-scripts"], "P8: ci.yml must run packaging-and-scripts verification");
  assert.ok(!rawWorkflows.get("ci.yml").includes("v0.9.1"), "P8: ci.yml must not hardcode v0.9.1");
  assert.ok(rawWorkflows.get("ci.yml").includes("scripts/build_pure_zed_release.sh resolve-tag"), "P8: ci.yml must use resolve-tag");

  const crossYaml = parsedWorkflows.get("cross-os-isa-syscalls.yml");
  const crossOn = crossYaml.on || crossYaml.true;
  for (const trigger of [crossOn.pull_request, crossOn.push]) {
    const paths = trigger?.paths || [];
    for (const requiredPath of [
      "zed/backend/**",
      "zed/prelude/rt_core/**",
      "zed/prelude/rt_exports_linux_alt/**",
      "zed/selfhost/codegen/rt_archive/**",
      "zed/selfhost/codegen/rt_zero_shim/**",
      "zed/selfhost/codegen/rt_zero_shim_e2e/**",
      "zed/selfhost/stage1_driver/**",
      "zed/selfhost/zedc_full/zero_shim_cli_bridge.zed",
      "scripts/build_pure_zed_release.sh",
      "zed/selfhost/tooling/py_migrated/tests_s2/**",
      "zed/selfhost/tooling/py_migrated/boot_gates/**",
    ]) {
      assert.ok(paths.includes(requiredPath), `P8: cross-os-isa-syscalls.yml trigger missing path ${requiredPath}`);
    }
    assert.ok(
      !paths.some((p) => p.includes("rt_" + "shim") || p.includes("mcp_tty_" + "bridge")),
      `P8: cross-os-isa-syscalls.yml trigger must not keep deleted legacy C-shim paths: ${JSON.stringify(paths)}`,
    );
  }
  const crossRaw = rawWorkflows.get("cross-os-isa-syscalls.yml");
  assert.ok(!crossRaw.includes("sed -n"), "P8: cross-os-isa-syscalls.yml must not duplicate inline flake.nix sed parsing");
  assert.equal(
    (crossRaw.match(/scripts\/build_pure_zed_release\.sh resolve-tag/g) || []).length,
    3,
    "P8: all 3 cross-os-isa-syscalls.yml jobs must use resolve-tag",
  );

  for (const docsWf of ["deploy-docs-firebase.yml", "firebase-hosting-pull-request.yml"]) {
    const dYaml = parsedWorkflows.get(docsWf);
    const dOn = dYaml.on || dYaml.true;
    const dPaths = (dOn.push || dOn.pull_request)?.paths || [];
    assert.ok(dPaths.includes("docs/site/**"), `P8: ${docsWf} must trigger on docs/site/**`);
    assert.ok(dPaths.includes("packaging/install.*"), `P8: ${docsWf} must trigger on packaging/install.*`);
    assert.ok(dPaths.includes("scripts/update_docs_site_release.sh"), `P8: ${docsWf} must trigger on scripts/update_docs_site_release.sh`);
  }
  console.log("PASS: P8 CI path filters, trigger coverage, and dynamic tag resolution");
}

// ============================================================================
// 4. P12 & P14: Workflow deduplication (Arch/Omarchy & npm), attestation docs,
//    and empirical execution of reusable packaging scripts
// ============================================================================
{
  for (const wf of ["release.yml", "publish-single-channel.yml"]) {
    const raw = rawWorkflows.get(wf);
    assert.ok(raw.includes("packaging/omarchy/build_arch_packages.sh"), `P14: ${wf} must delegate Arch build to build_arch_packages.sh`);
    assert.ok(raw.includes("packaging/omarchy/sync_omarchy_repo.sh"), `P14: ${wf} must delegate Omarchy sync to sync_omarchy_repo.sh`);
    assert.ok(raw.includes("packaging/npm/pack_and_smoke_test_npm.sh"), `P14: ${wf} must delegate npm pack+smoke to pack_and_smoke_test_npm.sh`);
    assert.ok(raw.includes("packaging/npm/publish_npm_tarballs.sh"), `P14: ${wf} must delegate npm publish to publish_npm_tarballs.sh`);
    assert.ok(!raw.includes("archlinux:latest"), `P14: ${wf} must not inline duplicated archlinux:latest docker script`);
    assert.ok(!raw.includes("pkgname = zedpl-bin"), `P14: ${wf} must not inline duplicated .PKGINFO builder`);
    assert.ok(!raw.includes("publish_if_missing()"), `P14: ${wf} must not inline duplicated npm publish_if_missing`);
  }

  // P12: SLSA attestation & SHA-256 verification guidance in INSTALL.md & release.yml
  const installMd = await fsp.readFile(path.join(repoRoot, "INSTALL.md"), "utf8");
  assert.ok(installMd.includes("gh attestation verify"), "P12: INSTALL.md must document gh attestation verify");
  assert.ok(installMd.includes("sha256sum -c"), "P12: INSTALL.md must document sha256sum verification");
  assert.ok(
    !/In addition to checking\s+SHA-256 digests,\s*(?:\n\s*```|$)/.test(installMd),
    "P12: INSTALL.md attestation intro sentence must not be truncated before the code block",
  );
  assert.ok(
    /In addition to checking[\s\S]*?SHA-256 digests,[\s\S]*?gh attestation verify[\s\S]*?:/m.test(installMd),
    "P12: INSTALL.md attestation intro sentence must be complete",
  );
  const releaseRaw = rawWorkflows.get("release.yml");
  assert.ok(releaseRaw.includes("gh attestation verify"), "P12: release.yml release notes must include gh attestation verify guidance");
  assert.ok(releaseRaw.includes("sha256sum -c"), "P12: release.yml release notes must include sha256sum verification guidance");

  // P14: AUR and Omarchy install hooks stay byte-identical and PKGBUILD installs 4 standalone binaries
  const aurInstall = await fsp.readFile(path.join(repoRoot, "packaging/aur/zedpl-bin.install"), "utf8");
  const omarchyInstall = await fsp.readFile(path.join(repoRoot, "packaging/omarchy/zedpl-bin.install"), "utf8");
  assert.equal(aurInstall, omarchyInstall, "P14: aur and omarchy zedpl-bin.install must stay identical");
  for (const rel of ["packaging/aur/PKGBUILD.tmpl", "packaging/omarchy/PKGBUILD.tmpl"]) {
    const txt = await fsp.readFile(path.join(repoRoot, rel), "utf8");
    assert.ok(!/\bln\s+-sf?\s+zedc\b/.test(txt), `P14: ${rel} must not symlink zedi/zedsh -> zedc`);
    assert.ok(txt.includes("for bin in zedc zedc-cross zedi zedsh; do"), `P14: ${rel} must install all 4 standalone binaries`);
  }

  // Empirical end-to-end test of reusable npm pack/smoke/publish + Arch local build + Chocolatey ARM64 render
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p14-reusable-"));
  try {
    const extracted = path.join(tmpDir, "bundle/extracted");
    for (const p of [
      { dir: "x86_64-linux", ext: "" },
      { dir: "aarch64-linux", ext: "" },
      { dir: "x86_64-macos", ext: "" },
      { dir: "aarch64-macos", ext: "" },
      { dir: "x86_64-windows", ext: ".exe" },
      { dir: "aarch64-windows", ext: ".exe" },
    ]) {
      const binDir = path.join(extracted, p.dir, "bin");
      await fsp.mkdir(binDir, { recursive: true });
      for (const name of ["zedc", "zedi", "zedsh"]) {
        const body = p.ext ? "MZ_MOCK" : `#!/usr/bin/env sh\necho "${name} 0.9.1"\n`;
        await fsp.writeFile(path.join(binDir, `${name}${p.ext}`), body, { mode: 0o755 });
      }
    }

    // Test packaging/npm/pack_and_smoke_test_npm.sh
    const outNpm = path.join(tmpDir, "dist-npm");
    const outTgz = path.join(tmpDir, "dist-npm-tarballs");
    const rPack = await runCmd("bash", [
      path.join(repoRoot, "packaging/npm/pack_and_smoke_test_npm.sh"),
      "v0.9.1",
      extracted,
      outNpm,
      outTgz,
    ]);
    assert.equal(rPack.status, 0, `pack_and_smoke_test_npm.sh failed: ${rPack.stderr}`);
    assert.ok(rPack.stdout.includes("zedc 0.9.1"), "pack_and_smoke_test_npm.sh must run zedc --version");

    // Test packaging/npm/publish_npm_tarballs.sh --dry-run (OIDC & staged modes, platforms before cli)
    const rPubOidc = await runCmd("bash", [
      path.join(repoRoot, "packaging/npm/publish_npm_tarballs.sh"),
      outTgz,
      "--dry-run",
    ], { env: { ...process.env, NODE_AUTH_TOKEN: "" } });
    assert.equal(rPubOidc.status, 0, `publish_npm_tarballs.sh OIDC dry-run failed: ${rPubOidc.stderr}`);
    const oidcLines = rPubOidc.stdout.trim().split("\n");
    assert.equal(oidcLines.length, 7, "expected 6 platform packages + 1 cli package");
    assert.ok(oidcLines[6].includes("@zedpl/cli@0.9.1"), "@zedpl/cli must publish last after platform packages");
    assert.ok(oidcLines.every((l) => l.includes("mode=publish")), "OIDC dry-run must use mode=publish");

    const rPubStage = await runCmd("bash", [
      path.join(repoRoot, "packaging/npm/publish_npm_tarballs.sh"),
      outTgz,
      "--dry-run",
    ], { env: { ...process.env, NODE_AUTH_TOKEN: "dummy-token" } });
    assert.equal(rPubStage.status, 0, `publish_npm_tarballs.sh stage dry-run failed: ${rPubStage.stderr}`);
    assert.ok(rPubStage.stdout.includes("mode=stage"), "token dry-run must use mode=stage");

    // Render manifests (verifies Chocolatey ARM64 + Omarchy install hook)
    const sumsPath = path.join(tmpDir, "SHA256SUMS.txt");
    const h = "a".repeat(64);
    const hArm = "b".repeat(64);
    await fsp.writeFile(
      sumsPath,
      [
        `${h}  zedpl-v0.9.1-x86_64-linux.tar.xz`,
        `${h}  zedpl-v0.9.1-aarch64-linux.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-macos.tar.xz`,
        `${h}  zedpl-v0.9.1-aarch64-macos.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-windows.zip`,
        `${hArm}  zedpl-v0.9.1-aarch64-windows.zip`,
      ].join("\n") + "\n",
    );
    const distChannels = path.join(tmpDir, "bundle/dist-channels");
    execFileSync("node", [path.join(repoRoot, "packaging/render_channel_manifests.mjs"), "v0.9.1", sumsPath, distChannels, "deadbeef"], {
      cwd: repoRoot,
      stdio: "pipe",
    });
    const chocoPs1 = await fsp.readFile(path.join(distChannels, "chocolatey/tools/chocolateyinstall.ps1"), "utf8");
    assert.ok(chocoPs1.includes("aarch64-windows.zip") && chocoPs1.includes(hArm), "P14: Chocolatey installer must support Windows ARM64");
    assert.ok(!chocoPs1.includes("__SHA256_"), "P14: rendered Chocolatey installer must have no unexpanded placeholders");

    // Empirical local Arch package build test
    const outArch = path.join(tmpDir, "dist-arch");
    const rArch = await runCmd("bash", [
      path.join(repoRoot, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local",
      "--tag", "v0.9.1",
      "--bundle-dir", path.join(tmpDir, "bundle"),
      "--out-dir", outArch,
      "--license", path.join(repoRoot, "LICENSE"),
    ]);
    assert.equal(rArch.status, 0, `build_arch_packages.sh --mode local failed: ${rArch.stderr}`);
    for (const arch of ["x86_64", "aarch64"]) {
      const pkgFile = path.join(outArch, arch, `zedpl-bin-0.9.1-1-${arch}.pkg.tar.zst`);
      const listing = execFileSync("tar", ["--zstd", "-tvf", pkgFile], { encoding: "utf8" });
      assert.match(listing, /^-rwxr-xr-x .*usr\/bin\/zedc$/m, `Arch ${arch} pkg missing standalone usr/bin/zedc`);
      assert.match(listing, /^-rwxr-xr-x .*usr\/bin\/zedi$/m, `P14: Arch ${arch} pkg must install standalone usr/bin/zedi`);
      assert.match(listing, /^-rwxr-xr-x .*usr\/bin\/zedsh$/m, `P14: Arch ${arch} pkg must install standalone usr/bin/zedsh`);
      assert.ok(!listing.includes("usr/bin/zedi ->"), `P14: Arch ${arch} pkg must not symlink zedi`);
      assert.ok(!listing.includes("usr/bin/zedsh ->"), `P14: Arch ${arch} pkg must not symlink zedsh`);
      const pkginfo = execFileSync("tar", ["--zstd", "-xOf", pkgFile, ".PKGINFO"], { encoding: "utf8" });
      assert.ok(pkginfo.includes("pkgver = 0.9.1-1"), `Arch ${arch} .PKGINFO wrong pkgver`);
      assert.ok(pkginfo.includes(`arch = ${arch}`), `Arch ${arch} .PKGINFO wrong arch`);
    }
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: P12 attestation guidance & P14 deduplicated npm/Arch/Chocolatey scripts");
}

// ============================================================================
// 5. R5: scripts/build_pure_zed_release.sh syntax, resolve-tag, sync-version,
//    and end-to-end build-native version injection + automatic restoration
// ============================================================================
{
  const bashScripts = [
    "scripts/build_pure_zed_release.sh",
    "scripts/sync_release_docs_pr.sh",
    "scripts/update_docs_site_release.sh",
    "packaging/scripts/install_pinned_tool.sh",
    "packaging/npm/pack_and_smoke_test_npm.sh",
    "packaging/npm/publish_npm_tarballs.sh",
    "packaging/omarchy/build_arch_packages.sh",
    "packaging/omarchy/sync_omarchy_repo.sh",
  ];
  for (const rel of bashScripts) {
    execFileSync("bash", ["-n", path.join(repoRoot, rel)], { stdio: "pipe" });
  }
  for (const rel of [
    "packaging/install.sh",
    "packaging/mise-asdf/bin/install",
    "packaging/mise-asdf/bin/list-all",
    "packaging/scripts/postinstall.sh",
    "packaging/scripts/preremove.sh",
  ]) {
    execFileSync("sh", ["-n", path.join(repoRoot, rel)], { stdio: "pipe" });
  }

  const buildScript = path.join(repoRoot, "scripts/build_pure_zed_release.sh");
  const resolvedTag = execFileSync("bash", [buildScript, "resolve-tag"], { encoding: "utf8" }).trim();
  assert.match(resolvedTag, /^v\d+\.\d+\.\d+/, `expected valid SemVer tag from resolve-tag, got: ${resolvedTag}`);

  const realVersionInfoPath = path.join(repoRoot, "zed/selfhost/zedc/version_info.zed");
  const realVersionInfoBefore = await fsp.readFile(realVersionInfoPath, "utf8");

  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-r5-ver-"));
  try {
    // 5a. Direct sync-version positive & negative tests on a temp copy
    const copyPath = path.join(tmpDir, "version_info.zed");
    await fsp.writeFile(copyPath, realVersionInfoBefore, "utf8");

    const rSync1 = await runCmd("bash", [buildScript, "sync-version", "--tag", "v0.9.1", "--version-file", copyPath]);
    assert.equal(rSync1.status, 0, `R5 sync-version v0.9.1 failed: ${rSync1.stderr}`);
    const after1 = await fsp.readFile(copyPath, "utf8");
    assert.ok(after1.includes('ZED_TOOL_VERSION: Utf8String = "0.9.1";'), "R5: expected 0.9.1 in synced version_info.zed");
    const nonCommentAfter1 = after1
      .split("\n")
      .filter((line) => !line.trimStart().startsWith("//"))
      .join("\n");
    assert.ok(!nonCommentAfter1.includes('"0.9.0"'), "R5: stale 0.9.0 in non-comment code must be replaced");
    assert.ok(after1.includes("PortCaps = [];"), "R5: surrounding source must stay intact");

    const rSyncPre = await runCmd("bash", [buildScript, "sync-version", "--tag", "0.9.2-rc.1", "--version-file", copyPath]);
    assert.equal(rSyncPre.status, 0, `R5 sync-version pre-release failed: ${rSyncPre.stderr}`);
    assert.ok(
      (await fsp.readFile(copyPath, "utf8")).includes('ZED_TOOL_VERSION: Utf8String = "0.9.2-rc.1";'),
      "R5: pre-release SemVer must sync cleanly",
    );

    // Negative: malformed / injection tags must fail closed and leave file untouched
    const snapBeforeBad = await fsp.readFile(copyPath, "utf8");
    for (const badTag of ["", "latest", 'v0.9.1"; rm -rf /', "v0.9"]) {
      const rBad = await runCmd("bash", [buildScript, "sync-version", "--tag", badTag, "--version-file", copyPath]);
      assert.notEqual(rBad.status, 0, `R5: invalid tag ${JSON.stringify(badTag)} must fail closed`);
    }
    assert.equal(await fsp.readFile(copyPath, "utf8"), snapBeforeBad, "R5: file must be untouched after rejected tags");

    // Negative: missing ZED_TOOL_VERSION declaration must fail closed
    const badFile = path.join(tmpDir, "missing_const.zed");
    await fsp.writeFile(badFile, "PortCaps = [];\n", "utf8");
    const rMissing = await runCmd("bash", [buildScript, "sync-version", "--tag", "v0.9.1", "--version-file", badFile]);
    assert.notEqual(rMissing.status, 0, "R5: file missing ZED_TOOL_VERSION must fail closed");

    // 5b. End-to-end sandboxed Zero-C-Shim build-native test proving build-native injects
    //     ZED_TOOL_VERSION BEFORE compiling bins/zedc_host/main.zed and leaves tracked
    //     version_info.zed untouched on BOTH success and failure!
    const fakeRepo = path.join(tmpDir, "fake_repo");
    await fsp.mkdir(path.join(fakeRepo, "scripts"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/zedc"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/zedc_full"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/stage1_driver"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedc_host"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedc_cross"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedi"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedsh"), { recursive: true });
    await fsp.copyFile(buildScript, path.join(fakeRepo, "scripts/build_pure_zed_release.sh"));
    await fsp.chmod(path.join(fakeRepo, "scripts/build_pure_zed_release.sh"), 0o755);
    await fsp.writeFile(path.join(fakeRepo, "LICENSE"), "MIT\n");
    await fsp.writeFile(path.join(fakeRepo, "README.md"), "# mock\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc/version_info.zed"), realVersionInfoBefore, "utf8");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedc_host/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedc_cross/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedi/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedsh/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/boot_main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/cross_main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/zedi_main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/zedsh_main.zed"), "main() -> int = 0;\n");

    const pureRtDir = path.join(tmpDir, "pure_rt_r5");
    await fsp.mkdir(pureRtDir, { recursive: true });
    await fsp.writeFile(
      path.join(pureRtDir, "zed_start.c"),
      [
        "#include <stdint.h>",
        "extern int64_t zed_main(int64_t m);",
        "void _start(void) {",
        "  int64_t rc = zed_main(0);",
        "  long code = (rc == 0) ? 0 : 1;",
        '  __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");',
        "  __builtin_unreachable();",
        "}",
        "",
      ].join("\n"),
    );
    await fsp.writeFile(
      path.join(pureRtDir, "rt_stub.c"),
      [
        "long g_s1_live_objects = 0;",
        "void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }",
        "long s1_verify_live_zero(void) { return 0; }",
        "long s1_int_return_main(long v) { return v; }",
        "",
      ].join("\n"),
    );
    const pureStartObj = path.join(pureRtDir, "zed_start.o");
    const pureRtStubObj = path.join(pureRtDir, "rt_stub.o");
    const pureRtArchive = path.join(pureRtDir, "libzed_rt_pure.a");
    execFileSync("cc", [
      "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-fno-asynchronous-unwind-tables",
      "-c", path.join(pureRtDir, "zed_start.c"), "-o", pureStartObj,
    ], { stdio: "pipe" });
    execFileSync("cc", [
      "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-fno-asynchronous-unwind-tables",
      "-c", path.join(pureRtDir, "rt_stub.c"), "-o", pureRtStubObj,
    ], { stdio: "pipe" });
    execFileSync("ar", ["rcs", pureRtArchive, pureRtStubObj], { stdio: "pipe" });

    const observedFile = path.join(tmpDir, "observed_version_info.zed");
    const mockBoot = path.join(tmpDir, "mock_boot_zedc");
    await fsp.writeFile(
      mockBoot,
      [
        "#!/usr/bin/env bash",
        "set -euo pipefail",
        'if [ "${1:-}" = "emit-obj" ]; then',
        "  shift",
        '  if [ "${1:-}" = "--target" ]; then shift 2; fi',
        '  src="$1"; out="$2"',
        '  if [[ "$src" == *bins/zedc_host/main.zed ]]; then',
        '    cp "$(dirname "$src")/../../zedc/version_info.zed" "' + observedFile + '"',
        '    if [ "${MOCK_BOOT_FAIL:-0}" = "1" ]; then exit 42; fi',
        "  fi",
        '  c_tmp="$(mktemp --suffix=.c)"',
        '  printf "#include <stdint.h>\\nint64_t zed_main(int64_t m) { (void)m; return 0; }\\n" > "$c_tmp"',
        '  cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$c_tmp" -o "$out"',
        '  rm -f "$c_tmp"',
        "  exit 0",
        "fi",
        'echo "mock-boot 0.9.0"',
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    // Success case: during emit-obj of boot_main.zed, version_info.zed MUST contain "0.9.1";
    // after build-native completes, version_info.zed MUST be restored to realVersionInfoBefore!
    const rBuildOk = await runCmd("bash", [
      path.join(fakeRepo, "scripts/build_pure_zed_release.sh"),
      "build-native",
      "--target", "x86_64-linux",
      "--tag", "v0.9.1",
      "--bootstrap-bin", mockBoot,
      "--pure-rt-archive", pureRtArchive,
      "--pure-start-obj", pureStartObj,
      "--skip-plugins",
      "--out-dir", path.join(tmpDir, "out_ok"),
      "--stage-dir", path.join(tmpDir, "stage_ok"),
    ]);
    assert.equal(rBuildOk.status, 0, `R5 sandbox build-native failed: ${rBuildOk.stderr}`);
    const observed = await fsp.readFile(observedFile, "utf8");
    assert.ok(
      observed.includes('ZED_TOOL_VERSION: Utf8String = "0.9.1";'),
      `R5: compiler must see injected 0.9.1 during build-native, got:\n${observed}`,
    );
    const restoredAfterOk = await fsp.readFile(path.join(fakeRepo, "zed/selfhost/zedc/version_info.zed"), "utf8");
    assert.equal(restoredAfterOk, realVersionInfoBefore, "R5: version_info.zed must be restored after successful build-native");
    assert.ok(
      (await fsp.stat(path.join(tmpDir, "stage_ok/lib/zed/rt/libzed_rt_pure.a"))).size > 0,
      "R5: Zero-C-Shim build-native must stage lib/zed/rt/libzed_rt_pure.a",
    );
    assert.ok(
      (await fsp.stat(path.join(tmpDir, "stage_ok/lib/zed/rt/zed_start.o"))).size > 0,
      "R5: Zero-C-Shim build-native must stage lib/zed/rt/zed_start.o",
    );

    // Failure case: if emit-obj fails mid-build, EXIT trap MUST STILL preserve tracked version_info.zed!
    const rBuildFail = await runCmd("bash", [
      path.join(fakeRepo, "scripts/build_pure_zed_release.sh"),
      "build-native",
      "--target", "x86_64-linux",
      "--tag", "v0.9.99",
      "--bootstrap-bin", mockBoot,
      "--pure-rt-archive", pureRtArchive,
      "--pure-start-obj", pureStartObj,
      "--skip-plugins",
      "--out-dir", path.join(tmpDir, "out_fail"),
      "--stage-dir", path.join(tmpDir, "stage_fail"),
    ], { env: { ...process.env, MOCK_BOOT_FAIL: "1" } });
    assert.notEqual(rBuildFail.status, 0, "expected sandbox failure build to exit non-zero");
    const observedFail = await fsp.readFile(observedFile, "utf8");
    assert.ok(observedFail.includes('ZED_TOOL_VERSION: Utf8String = "0.9.99";'), "R5: expected 0.9.99 injected before failure");
    const restoredAfterFail = await fsp.readFile(path.join(fakeRepo, "zed/selfhost/zedc/version_info.zed"), "utf8");
    assert.equal(restoredAfterFail, realVersionInfoBefore, "R5: version_info.zed must be restored even when build-native fails");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }

  // Real repo version_info.zed was never touched
  assert.equal(await fsp.readFile(realVersionInfoPath, "utf8"), realVersionInfoBefore);
  console.log("PASS: R5 shell syntax, resolve-tag, sync-version, and build-native injection/restore");
}

// ============================================================================
// 6. P16: wasi_main.zed imports ZED_TOOL_VERSION, build-wasi verifies tag
//    version, signal traps exit 130/143 on INT/TERM, build-native never
//    mutates tracked version_info.zed, flake.nix == version_info.zed sync
//    check, and sync_omarchy_repo.sh uses http.extraHeader (no token in URL)
// ============================================================================
{
  // 6a. wasi_main.zed must import ZED_TOOL_VERSION from zedc.version_info (no hardcoded 0.9.0)
  const wasiMainPath = path.join(repoRoot, "zed/selfhost/stage1_driver/wasi_main.zed");
  const wasiMainSrc = await fsp.readFile(wasiMainPath, "utf8");
  assert.ok(
    wasiMainSrc.includes("import zedc.version_info.{ZED_TOOL_VERSION};"),
    "P16: wasi_main.zed must import ZED_TOOL_VERSION from zedc.version_info",
  );
  assert.ok(
    !wasiMainSrc.includes("0.9.0"),
    "P16: wasi_main.zed must not hardcode version 0.9.0",
  );

  // 6b. build_pure_zed_release.sh build-wasi syncs version into staged workspace and checks tag version
  const buildScript = path.join(repoRoot, "scripts/build_pure_zed_release.sh");
  const buildSrc = await fsp.readFile(buildScript, "utf8");
  assert.ok(
    buildSrc.includes("zedc/version_info.zed") && buildSrc.includes('zed-wasi ${expected_ver}'),
    "P16: build-wasi must sync zedc/version_info.zed into WASI workspace and verify printed version matches --tag",
  );

  // 6c. Signal traps: ZERO `trap ... EXIT INT TERM` in build_pure_zed_release.sh,
  //     packaging/install.sh, docs/site/install.sh, sync_omarchy_repo.sh,
  //     update_docs_site_release.sh, and sync_release_docs_pr.sh!
  for (const rel of [
    "scripts/build_pure_zed_release.sh",
    "scripts/update_docs_site_release.sh",
    "scripts/sync_release_docs_pr.sh",
    "packaging/install.sh",
    "docs/site/install.sh",
    "packaging/omarchy/sync_omarchy_repo.sh",
  ]) {
    const txt = await fsp.readFile(path.join(repoRoot, rel), "utf8");
    assert.ok(
      !/trap\s+[^\n]*EXIT\s+INT\s+TERM/.test(txt),
      `P16: ${rel} must not use broken 'trap ... EXIT INT TERM' pattern`,
    );
    assert.ok(
      txt.includes("trap 'exit 130' INT") && txt.includes("trap 'exit 143' TERM"),
      `P16: ${rel} must trap INT -> exit 130 and TERM -> exit 143`,
    );
  }
  for (const rel of [
    "scripts/update_docs_site_release.sh",
    "scripts/sync_release_docs_pr.sh",
    "packaging/omarchy/sync_omarchy_repo.sh",
  ]) {
    const txt = await fsp.readFile(path.join(repoRoot, rel), "utf8");
    assert.ok(
      txt.includes("trap 'exit 129' HUP"),
      `P16: ${rel} must trap HUP -> exit 129`,
    );
  }

  // Empirical SIGTERM test on build_pure_zed_release.sh: receiving SIGTERM mid-build
  // MUST terminate with exit 143, run EXIT cleanup, and NEVER continue to later stages!
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p16-"));
  try {
    const fakeRepo = path.join(tmpDir, "fake_repo");
    await fsp.mkdir(path.join(fakeRepo, "scripts"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/zedc"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/zedc_full"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/stage1_driver"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedc_host"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedc_cross"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedi"), { recursive: true });
    await fsp.mkdir(path.join(fakeRepo, "zed/selfhost/bins/zedsh"), { recursive: true });
    await fsp.copyFile(buildScript, path.join(fakeRepo, "scripts/build_pure_zed_release.sh"));
    await fsp.chmod(path.join(fakeRepo, "scripts/build_pure_zed_release.sh"), 0o755);
    await fsp.writeFile(path.join(fakeRepo, "LICENSE"), "MIT\n");
    await fsp.writeFile(path.join(fakeRepo, "README.md"), "# mock\n");
    const origVerInfo = await fsp.readFile(path.join(repoRoot, "zed/selfhost/zedc/version_info.zed"), "utf8");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc/version_info.zed"), origVerInfo, "utf8");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedc_host/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedc_cross/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedi/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/bins/zedsh/main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/boot_main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/cross_main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/zedi_main.zed"), "main() -> int = 0;\n");
    await fsp.writeFile(path.join(fakeRepo, "zed/selfhost/zedc_full/zedsh_main.zed"), "main() -> int = 0;\n");

    const pureRtDir = path.join(tmpDir, "pure_rt_p16");
    await fsp.mkdir(pureRtDir, { recursive: true });
    await fsp.writeFile(
      path.join(pureRtDir, "zed_start.c"),
      [
        "#include <stdint.h>",
        "extern int64_t zed_main(int64_t m);",
        "void _start(void) {",
        "  int64_t rc = zed_main(0);",
        "  long code = (rc == 0) ? 0 : 1;",
        '  __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");',
        "  __builtin_unreachable();",
        "}",
        "",
      ].join("\n"),
    );
    await fsp.writeFile(
      path.join(pureRtDir, "rt_stub.c"),
      [
        "long g_s1_live_objects = 0;",
        "void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }",
        "long s1_verify_live_zero(void) { return 0; }",
        "long s1_int_return_main(long v) { return v; }",
        "",
      ].join("\n"),
    );
    const pureStartObj = path.join(pureRtDir, "zed_start.o");
    const pureRtStubObj = path.join(pureRtDir, "rt_stub.o");
    const pureRtArchive = path.join(pureRtDir, "libzed_rt_pure.a");
    execFileSync("cc", [
      "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-fno-asynchronous-unwind-tables",
      "-c", path.join(pureRtDir, "zed_start.c"), "-o", pureStartObj,
    ], { stdio: "pipe" });
    execFileSync("cc", [
      "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pic", "-fno-asynchronous-unwind-tables",
      "-c", path.join(pureRtDir, "rt_stub.c"), "-o", pureRtStubObj,
    ], { stdio: "pipe" });
    execFileSync("ar", ["rcs", pureRtArchive, pureRtStubObj], { stdio: "pipe" });

    const trackedObserved = path.join(tmpDir, "tracked_during_emit.zed");
    const stagedObserved = path.join(tmpDir, "staged_during_emit.zed");
    const stage3RanMarker = path.join(tmpDir, "stage3_ran");
    const mockBoot = path.join(tmpDir, "mock_boot_sigterm");
    await fsp.writeFile(
      mockBoot,
      [
        "#!/usr/bin/env bash",
        "set -euo pipefail",
        'if [ "${1:-}" = "emit-obj" ]; then',
        "  shift",
        '  if [ "${1:-}" = "--target" ]; then shift 2; fi',
        '  src="$1"; out="$2"',
        '  if [[ "$src" == *bins/zedc_host/main.zed ]]; then',
        `    cp "${path.join(fakeRepo, "zed/selfhost/zedc/version_info.zed")}" "${trackedObserved}"`,
        '    staged_ver="$(dirname "$src")/../../zedc/version_info.zed"',
        `    cp "$staged_ver" "${stagedObserved}"`,
        '    if [ "${MOCK_SEND_SIGTERM:-0}" = "1" ]; then',
        "      kill -TERM $PPID",
        "    fi",
        "  fi",
        '  c_tmp="$(mktemp --suffix=.c)"',
        '  printf "#include <stdint.h>\\nint64_t zed_main(int64_t m) { (void)m; return 0; }\\n" > "$c_tmp"',
        '  cc -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$c_tmp" -o "$out"',
        '  rm -f "$c_tmp"',
        "  exit 0",
        "fi",
        'echo "mock-boot 0.9.0"',
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    const mockLdDir = path.join(tmpDir, "mock_ld_bin");
    await fsp.mkdir(mockLdDir, { recursive: true });
    const mockLd = path.join(mockLdDir, "ld");
    await fsp.writeFile(
      mockLd,
      [
        "#!/usr/bin/env bash",
        'for a in "$@"; do',
        '  if [[ "$a" == *s2_zedc* ]]; then',
        `    touch "${stage3RanMarker}"`,
        "  fi",
        "done",
        'if command -v ld.lld >/dev/null 2>&1; then exec ld.lld "$@"; fi',
        'exec /usr/bin/ld "$@"',
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    // P16.2: SIGTERM during emit-obj MUST stop immediately with exit 143 (NOT continue to link s2_zedc!)
    const rTerm = await runCmd(
      "bash",
      [
        path.join(fakeRepo, "scripts/build_pure_zed_release.sh"),
        "build-native",
        "--target", "x86_64-linux",
        "--tag", "v0.9.2",
        "--bootstrap-bin", mockBoot,
        "--pure-rt-archive", pureRtArchive,
        "--pure-start-obj", pureStartObj,
        "--ld", mockLd,
        "--skip-plugins",
        "--out-dir", path.join(tmpDir, "out_term"),
        "--stage-dir", path.join(tmpDir, "stage_term"),
      ],
      { env: { ...process.env, MOCK_SEND_SIGTERM: "1" } },
    );
    assert.equal(rTerm.status, 143, `P16: SIGTERM must exit 143, got status=${rTerm.status} sig=${rTerm.signal} stderr=${rTerm.stderr}`);
    await assert.rejects(
      () => fsp.access(stage3RanMarker),
      "P16: build_pure_zed_release.sh must NOT continue executing link/stage after SIGTERM",
    );

    // P16.3: Tracked version_info.zed must NEVER be mutated even while emit-obj is running!
    assert.equal(
      await fsp.readFile(trackedObserved, "utf8"),
      origVerInfo,
      "P16: tracked zed/selfhost/zedc/version_info.zed must NOT be mutated during build-native",
    );
    assert.ok(
      (await fsp.readFile(stagedObserved, "utf8")).includes('ZED_TOOL_VERSION: Utf8String = "0.9.2";'),
      "P16: staged copy of version_info.zed must contain injected tag version 0.9.2",
    );

    // P16.2b: Empirical SIGTERM test on packaging/install.sh
    const installDir = path.join(tmpDir, "inst_term_bin");
    const rInstTerm = await withServer((req, res) => {
      // Hold connection briefly while client receives SIGTERM
      setTimeout(() => {
        if (!res.writableEnded) {
          res.writeHead(200);
          res.end("slow");
        }
      }, 400);
    }, async (baseUrl) => {
      const child = spawn("sh", [path.join(repoRoot, "packaging/install.sh")], {
        env: {
          ...process.env,
          ZED_VERSION: "v0.9.1",
          ZED_INSTALL_DIR: installDir,
          ZED_DOWNLOAD_BASE_URL: baseUrl,
        },
        stdio: ["ignore", "pipe", "pipe"],
      });
      await new Promise((r) => setTimeout(r, 80));
      child.kill("SIGTERM");
      return new Promise((resolve, reject) => {
        child.on("error", reject);
        child.on("close", (status, signal) => resolve({ status, signal }));
      });
    });
    assert.ok(
      rInstTerm.status === 143 || rInstTerm.signal === "SIGTERM",
      `P16: install.sh must terminate cleanly on SIGTERM (exit 143 or SIGTERM), got ${JSON.stringify(rInstTerm)}`,
    );

    // P16.4: check-version-sync passes on repo and fails closed on mismatch
    const rSyncOk = await runCmd("bash", [buildScript, "check-version-sync"]);
    assert.equal(rSyncOk.status, 0, `P16: check-version-sync failed on real repo: ${rSyncOk.stderr}`);

    const badFlake = path.join(tmpDir, "flake_mismatch.nix");
    await fsp.writeFile(badFlake, '{\n  version = "9.9.9";\n}\n', "utf8");
    const rSyncBad = await runCmd("bash", [
      buildScript,
      "check-version-sync",
      "--flake", badFlake,
      "--version-file", path.join(repoRoot, "zed/selfhost/zedc/version_info.zed"),
    ]);
    assert.notEqual(rSyncBad.status, 0, "P16: check-version-sync must fail when flake.nix and version_info.zed disagree");
    assert.ok(
      rawWorkflows.get("ci.yml").includes("scripts/build_pure_zed_release.sh check-version-sync"),
      "P16: ci.yml must run check-version-sync",
    );

    // P16.5: sync_omarchy_repo.sh must pass BOT_TOKEN via GIT_CONFIG_COUNT env vars (never in URL, argv, or .git/config)
    const omarchySyncPath = path.join(repoRoot, "packaging/omarchy/sync_omarchy_repo.sh");
    const omarchySyncSrc = await fsp.readFile(omarchySyncPath, "utf8");
    assert.ok(
      !/x-access-token:\$\{?BOT_TOKEN\}?@/.test(omarchySyncSrc),
      "P16: sync_omarchy_repo.sh must not embed BOT_TOKEN in git clone URL",
    );
    assert.ok(
      omarchySyncSrc.includes("GIT_CONFIG_COUNT=1")
        && omarchySyncSrc.includes('GIT_CONFIG_KEY_0="http.https://github.com/.extraHeader"')
        && omarchySyncSrc.includes("Authorization: Basic"),
      "P16: sync_omarchy_repo.sh must pass Authorization: Basic via GIT_CONFIG_COUNT env vars",
    );
    assert.ok(
      !omarchySyncSrc.includes("-c \"http.https://github.com/.extraHeader"),
      "P16: sync_omarchy_repo.sh must not pass auth header via git -c argv",
    );

    const mockBin = path.join(tmpDir, "mock_git_bin");
    await fsp.mkdir(mockBin, { recursive: true });
    const gitLog = path.join(tmpDir, "git_calls.log");
    const gitEnvLog = path.join(tmpDir, "git_env.log");
    const gitConfigSnap = path.join(tmpDir, "git_config_snap.txt");
    await fsp.writeFile(
      path.join(mockBin, "git"),
      [
        "#!/usr/bin/env bash",
        "set -euo pipefail",
        `printf '%s\\n' "$*" >> "${gitLog}"`,
        `printf 'CMD=%s CNT=%s KEY=%s VAL=%s\\n' "$1" "\${GIT_CONFIG_COUNT:-}" "\${GIT_CONFIG_KEY_0:-}" "\${GIT_CONFIG_VALUE_0:-}" >> "${gitEnvLog}"`,
        'args=("$@")',
        'for ((i=0; i<${#args[@]}; i++)); do',
        '  if [ "${args[$i]}" = "clone" ]; then',
        '    url="${args[$((i+1))]}"',
        '    dest="${args[$((i+2))]}"',
        '    mkdir -p "$dest/.git"',
        '    printf "[remote \\"origin\\"]\\n\\turl = %s\\n" "$url" > "$dest/.git/config"',
        `    cp "$dest/.git/config" "${gitConfigSnap}"`,
        "    exit 0",
        "  fi",
        '  if [ "${args[$i]}" = "diff" ]; then',
        "    exit 1",
        "  fi",
        "done",
        "exit 0",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    const mockArchDir = path.join(tmpDir, "omarchy_arch");
    const mockBundleDir = path.join(tmpDir, "omarchy_bundle");
    await fsp.mkdir(path.join(mockArchDir, "x86_64"), { recursive: true });
    await fsp.mkdir(path.join(mockArchDir, "aarch64"), { recursive: true });
    await fsp.mkdir(path.join(mockBundleDir, "dist-channels/omarchy/.omarchy"), { recursive: true });
    await fsp.writeFile(path.join(mockArchDir, "x86_64/zedpl-bin-0.9.1-1-x86_64.pkg.tar.zst"), "x");
    await fsp.writeFile(path.join(mockArchDir, "aarch64/zedpl-bin-0.9.1-1-aarch64.pkg.tar.zst"), "a");
    await fsp.writeFile(path.join(mockBundleDir, "dist-channels/omarchy/PKGBUILD"), "pkgver=0.9.1\n");
    await fsp.writeFile(path.join(mockBundleDir, "dist-channels/omarchy/zedpl-bin.install"), "post_install() {}\n");
    await fsp.writeFile(path.join(mockBundleDir, "dist-channels/omarchy/.omarchy/package.json"), "{}\n");

    const secretTok = "ghs_super_secret_p16_token";
    const expectedB64 = Buffer.from(`x-access-token:${secretTok}`, "utf8").toString("base64");
    const rSyncSite = await runCmd(
      "bash",
      [
        omarchySyncPath,
        "--tag", "v0.9.1",
        "--arch-dir", mockArchDir,
        "--bundle-dir", mockBundleDir,
        "--sync-site",
      ],
      { env: { ...process.env, BOT_TOKEN: secretTok, PATH: `${mockBin}:${process.env.PATH}` } },
    );
    assert.equal(rSyncSite.status, 0, `P16: sync_omarchy_repo.sh --sync-site failed: ${rSyncSite.stderr}`);
    const calls = await fsp.readFile(gitLog, "utf8");
    const envLines = (await fsp.readFile(gitEnvLog, "utf8")).split("\n");
    const cloneLine = calls.split("\n").find((l) => l.includes("clone"));
    const pushLine = calls.split("\n").find((l) => l.includes("push"));
    assert.ok(cloneLine && !cloneLine.includes(secretTok) && !cloneLine.includes(expectedB64), `P16: clone argv must never expose token or auth header: ${cloneLine}`);
    assert.ok(pushLine && !pushLine.includes(secretTok) && !pushLine.includes(expectedB64), `P16: push argv must never expose token or auth header: ${pushLine}`);
    const cloneEnv = envLines.find((l) => l.startsWith("CMD=clone "));
    const pushEnv = envLines.find((l) => l.startsWith("CMD=push "));
    assert.ok(cloneEnv && cloneEnv.includes("CNT=1 KEY=http.https://github.com/.extraHeader") && cloneEnv.includes(`VAL=Authorization: Basic ${expectedB64}`), `P16: clone must pass env auth: ${cloneEnv}`);
    assert.ok(pushEnv && pushEnv.includes("CNT=1 KEY=http.https://github.com/.extraHeader") && pushEnv.includes(`VAL=Authorization: Basic ${expectedB64}`), `P16: push must pass env auth: ${pushEnv}`);
    const cfgSnap = await fsp.readFile(gitConfigSnap, "utf8");
    assert.ok(!cfgSnap.includes(secretTok) && !cfgSnap.includes(expectedB64), `P16: .git/config must never contain token: ${cfgSnap}`);
    assert.ok(cfgSnap.includes("https://github.com/ZedPL/zedpl.github.io.git"), `P16: remote URL must stay clean: ${cfgSnap}`);
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: P16 wasi_main version sync, signal traps (HUP/INT/TERM), non-mutating build, flake/version sync, & omarchy GIT_CONFIG_COUNT auth");
}

// ============================================================================
// 7. P6: release.yml publish_docs_playground opens PR syncing generated
//    docs/site/api/ & docs/site/wasm/ onto main without overwriting newer
//    docs/site/ edits, and scripts/sync_release_docs_pr.sh works end-to-end
// ============================================================================
{
  const releaseYaml = parsedWorkflows.get("release.yml");
  const docsJob = releaseYaml.jobs.publish_docs_playground;
  assert.equal(docsJob.permissions?.contents, "write", "P6: publish_docs_playground must have contents: write");
  assert.equal(docsJob.permissions?.["pull-requests"], "write", "P6: publish_docs_playground must have pull-requests: write");
  assert.ok(
    docsJob.steps.some((s) => (s.run || "").includes("scripts/sync_release_docs_pr.sh")),
    "P6: publish_docs_playground must invoke scripts/sync_release_docs_pr.sh",
  );

  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p6-sync-"));
  try {
    const bareOrigin = path.join(tmpDir, "origin.git");
    const seedWork = path.join(tmpDir, "seed");
    const relWork = path.join(tmpDir, "release_checkout");
    execFileSync("git", ["init", "--bare", "--initial-branch=main", bareOrigin], { stdio: "pipe" });
    execFileSync("git", ["clone", bareOrigin, seedWork], { stdio: "pipe" });
    execFileSync("git", ["-C", seedWork, "config", "user.name", "Test"], { stdio: "pipe" });
    execFileSync("git", ["-C", seedWork, "config", "user.email", "test@example.com"], { stdio: "pipe" });

    await fsp.mkdir(path.join(seedWork, "docs/site/api"), { recursive: true });
    await fsp.mkdir(path.join(seedWork, "docs/site/wasm"), { recursive: true });
    await fsp.writeFile(path.join(seedWork, "docs/site/index.html"), "<h1>v0.9.0</h1>\n");
    await fsp.writeFile(path.join(seedWork, "docs/site/api/index.html"), "<h1>API v0.9.0</h1>\n");
    await fsp.writeFile(path.join(seedWork, "docs/site/wasm/zed_playground.wasm"), "WASM_OLD");
    execFileSync("git", ["-C", seedWork, "add", "."], { stdio: "pipe" });
    execFileSync("git", ["-C", seedWork, "commit", "-m", "initial v0.9.0"], { stdio: "pipe" });
    execFileSync("git", ["-C", seedWork, "tag", "v0.9.1"], { stdio: "pipe" });
    execFileSync("git", ["-C", seedWork, "push", "origin", "main", "v0.9.1"], { stdio: "pipe" });

    // Simulate a typo fix landing on main AFTER tag v0.9.1 was cut
    await fsp.writeFile(path.join(seedWork, "docs/site/index.html"), "<h1>v0.9.0 typo fixed on main</h1>\n");
    execFileSync("git", ["-C", seedWork, "add", "docs/site/index.html"], { stdio: "pipe" });
    execFileSync("git", ["-C", seedWork, "commit", "-m", "fix typo on main"], { stdio: "pipe" });
    execFileSync("git", ["-C", seedWork, "push", "origin", "main"], { stdio: "pipe" });

    // Simulate detached release tag checkout with freshly generated v0.9.1 API docs & WASM
    execFileSync("git", ["clone", "--branch", "v0.9.1", bareOrigin, relWork], { stdio: "pipe" });
    await fsp.writeFile(path.join(relWork, "docs/site/api/index.html"), "<h1>API v0.9.1</h1>\n");
    await fsp.writeFile(path.join(relWork, "docs/site/api/new_module.html"), "<p>new</p>\n");
    await fsp.writeFile(path.join(relWork, "docs/site/wasm/zed_playground.wasm"), "WASM_NEW");
    await fsp.writeFile(path.join(relWork, "docs/site/wasm/zedc-wasm32-wasi.wasm"), "WASI_NEW");

    const mockGhDir = path.join(tmpDir, "mock_gh");
    await fsp.mkdir(mockGhDir, { recursive: true });
    const ghLog = path.join(tmpDir, "gh_calls.log");
    const prState = path.join(tmpDir, "pr_exists");
    await fsp.writeFile(
      path.join(mockGhDir, "gh"),
      [
        "#!/usr/bin/env bash",
        "set -euo pipefail",
        `printf '%s\\n' "$*" >> "${ghLog}"`,
        'if [ "$1" = "pr" ] && [ "$2" = "list" ]; then',
        `  if [ -f "${prState}" ]; then echo "https://github.com/ZedPL/zedc/pull/999"; fi`,
        "  exit 0",
        "fi",
        'if [ "$1" = "pr" ] && [ "$2" = "create" ]; then',
        `  touch "${prState}"`,
        '  echo "https://github.com/ZedPL/zedc/pull/999"',
        "  exit 0",
        "fi",
        "exit 1",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    const syncScript = path.join(repoRoot, "scripts/sync_release_docs_pr.sh");
    const envWithGh = { ...process.env, PATH: `${mockGhDir}:${process.env.PATH}` };

    // First run creates branch chore/docs-sync-v0.9.1 off origin/main and opens PR
    const r1 = await runCmd("bash", [syncScript, "--tag", "v0.9.1", "--base", "main", "--repo-dir", relWork], { env: envWithGh });
    assert.equal(r1.status, 0, `P6 sync_release_docs_pr.sh run 1 failed: ${r1.stderr}`);
    assert.ok(r1.stdout.includes("Opened docs sync PR"), `expected PR creation output, got: ${r1.stdout}`);

    // Verify pushed branch preserves main's typo fix in docs/site/index.html AND updates api/ & wasm/
    const idxOnBranch = execFileSync("git", ["-C", bareOrigin, "show", "chore/docs-sync-v0.9.1:docs/site/index.html"], { encoding: "utf8" });
    assert.ok(idxOnBranch.includes("typo fixed on main"), "P6: sync PR must preserve newer docs/site/index.html on main");
    const apiOnBranch = execFileSync("git", ["-C", bareOrigin, "show", "chore/docs-sync-v0.9.1:docs/site/api/index.html"], { encoding: "utf8" });
    assert.ok(apiOnBranch.includes("API v0.9.1"), "P6: sync PR must include newly generated API docs");
    const wasmOnBranch = execFileSync("git", ["-C", bareOrigin, "show", "chore/docs-sync-v0.9.1:docs/site/wasm/zed_playground.wasm"], { encoding: "utf8" });
    assert.equal(wasmOnBranch, "WASM_NEW", "P6: sync PR must include newly generated playground WASM");

    // Second run is idempotent (updates branch, does NOT create duplicate PR)
    const r2 = await runCmd("bash", [syncScript, "--tag", "v0.9.1", "--base", "main", "--repo-dir", relWork], { env: envWithGh });
    assert.equal(r2.status, 0, `P6 sync_release_docs_pr.sh run 2 failed: ${r2.stderr}`);
    assert.ok(r2.stdout.includes("Updated existing docs sync PR"), `expected idempotent PR update, got: ${r2.stdout}`);
    const ghCalls = (await fsp.readFile(ghLog, "utf8")).trim().split("\n");
    assert.equal(ghCalls.filter((l) => l.startsWith("pr create")).length, 1, "P6: gh pr create must be called only once");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: P6 release.yml docs sync PR workflow & scripts/sync_release_docs_pr.sh");
}

// ============================================================================
// 8. P6 & P7 residual: deploy-docs-firebase.yml fail-closed release asset
//    refresh (dead release trigger removed, zero stale repo-staged fallback),
//    and packaging/omarchy/build_arch_packages.sh @sha256 digest enforcement +
//    dated Arch Linux Archive mirror + pacman -Syu
// ============================================================================
{
  // 8a. P6: deploy-docs-firebase.yml removes dead release: [published] trigger & fails closed
  const deployDocsYaml = parsedWorkflows.get("deploy-docs-firebase.yml");
  const deployDocsOn = deployDocsYaml.on || deployDocsYaml.true;
  assert.equal(
    deployDocsOn?.release,
    undefined,
    "P6: deploy-docs-firebase.yml must not keep dead release: types: [published] trigger",
  );
  assert.ok(
    deployDocsOn?.workflow_dispatch?.inputs?.release_tag !== undefined,
    "P6: deploy-docs-firebase.yml workflow_dispatch must expose optional release_tag input",
  );
  assert.equal(
    deployDocsYaml.concurrency?.["cancel-in-progress"],
    false,
    "P6: deploy-docs-firebase.yml must serialize live deploys with concurrency.cancel-in-progress: false",
  );

  const deployDocsSteps = deployDocsYaml.jobs?.deploy?.steps || [];
  const refreshStep = deployDocsSteps.find((s) => (s.run || "").includes("scripts/update_docs_site_release.sh"));
  assert.ok(refreshStep, "P6: deploy-docs-firebase.yml must have a docs refresh step");
  assert.ok(
    typeof refreshStep.env?.REQUESTED_TAG === "string"
      && refreshStep.env.REQUESTED_TAG.includes("inputs.release_tag")
      && !refreshStep.env.REQUESTED_TAG.includes("github.event.release"),
    "P6: deploy-docs-firebase.yml must pass inputs.release_tag via env.REQUESTED_TAG without dead github.event.release reference",
  );
  const refreshRun = refreshStep.run || "";
  assert.ok(
    !refreshRun.includes("${{ inputs.") && !refreshRun.includes("${{ github.event."),
    "P6: deploy-docs-firebase.yml must not interpolate untrusted event/input expressions directly into shell run",
  );
  assert.ok(
    refreshRun.includes("zed_playground.wasm") && refreshRun.includes("zedc-wasm32-wasi.wasm"),
    "P6: deploy-docs-firebase.yml must download playground and WASI WASM assets from release",
  );
  assert.ok(
    !refreshRun.includes("falling back to repo-staged"),
    "P6: deploy-docs-firebase.yml must fail closed instead of silently falling back to stale repo-staged docs/site assets",
  );
  assert.ok(
    refreshRun.includes("refusing to deploy") && refreshRun.includes("exit 1"),
    "P6: deploy-docs-firebase.yml must fail closed with exit 1 when release tag or assets are missing",
  );
  assert.ok(
    refreshRun.includes("trap 'exit 129' HUP")
      && refreshRun.includes("trap 'exit 130' INT")
      && refreshRun.includes("trap 'exit 143' TERM"),
    "P6: deploy-docs-firebase.yml refresh step must install clean HUP/INT/TERM signal traps",
  );

  // 8b. P7 residual: packaging/omarchy/build_arch_packages.sh strict @sha256:<64-hex> + dated Arch archive + pacman -Syu
  const archScriptPath = path.join(repoRoot, "packaging/omarchy/build_arch_packages.sh");
  const archSrc = await fsp.readFile(archScriptPath, "utf8");
  assert.ok(
    !archSrc.includes("archlinux:latest"),
    "P7: packaging/omarchy/build_arch_packages.sh must not hardcode floating archlinux:latest",
  );
  assert.match(
    archSrc,
    /ARCH_IMAGE_REF="\$\{ARCH_IMAGE_REF:-archlinux:base-[0-9.]+@sha256:[0-9a-f]{64}\}"/,
    "P7: build_arch_packages.sh must default ARCH_IMAGE_REF to a pinned archlinux tag+sha256 digest",
  );
  assert.ok(
    archSrc.includes("https://archive.archlinux.org/repos/"),
    "P7: build_arch_packages.sh must pin a dated Arch Linux Archive mirrorlist for reproducible builds",
  );
  assert.ok(
    archSrc.includes("pacman -Syu --noconfirm"),
    "P7: build_arch_packages.sh must run full upgrade 'pacman -Syu --noconfirm' instead of partial-upgrade 'pacman -Sy'",
  );
  assert.ok(
    !/pacman\s+-Sy(?:\s|$)/.test(archSrc),
    "P7: build_arch_packages.sh must not run partial-upgrade 'pacman -Sy'",
  );

  // Empirical docker-mode verification with mock docker binary
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p7-arch-docker-"));
  try {
    const mockBundle = path.join(tmpDir, "bundle");
    const mockOut = path.join(tmpDir, "out");
    const mockBin = path.join(tmpDir, "mock_bin");
    const dockerLog = path.join(tmpDir, "docker_args.log");
    await fsp.mkdir(mockBundle, { recursive: true });
    await fsp.mkdir(mockBin, { recursive: true });

    await fsp.writeFile(
      path.join(mockBin, "docker"),
      [
        "#!/usr/bin/env bash",
        "set -euo pipefail",
        `printf '%s\\n' "$@" > "${dockerLog}"`,
        "exit 0",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    const mockEnv = { ...process.env, PATH: `${mockBin}:${process.env.PATH}` };
    delete mockEnv.ARCH_IMAGE_REF;
    delete mockEnv.ARCH_ARCHIVE_DATE;

    // Default pinned ARCH_IMAGE_REF succeeds and invokes docker with pinned digest, dated archive, & pacman -Syu
    const rDefault = await runCmd("bash", [
      archScriptPath,
      "--mode", "docker",
      "--tag", "v0.9.1",
      "--bundle-dir", mockBundle,
      "--out-dir", mockOut,
      "--license", path.join(repoRoot, "LICENSE"),
    ], { env: mockEnv });
    assert.equal(rDefault.status, 0, `P7: default docker mode failed: ${rDefault.stderr}`);
    const defaultArgs = await fsp.readFile(dockerLog, "utf8");
    assert.match(
      defaultArgs,
      /archlinux:base-[0-9.]+@sha256:[0-9a-f]{64}/,
      `P7: docker run must receive pinned archlinux digest, got:\n${defaultArgs}`,
    );
    assert.ok(
      defaultArgs.includes("https://archive.archlinux.org/repos/") && defaultArgs.includes("2026/12/20"),
      `P7: docker run script must configure dated Arch Linux Archive mirrorlist, got:\n${defaultArgs}`,
    );
    assert.ok(
      defaultArgs.includes("pacman -Syu --noconfirm"),
      `P7: docker run script must invoke pacman -Syu --noconfirm, got:\n${defaultArgs}`,
    );
    assert.ok(
      !/pacman\s+-Sy(?:\s|$)/.test(defaultArgs),
      `P7: docker run script must not invoke partial-upgrade pacman -Sy, got:\n${defaultArgs}`,
    );

    // Configurable ARCH_IMAGE_REF override works for @sha256-pinned refs (including host:port registry)
    for (const customRef of [
      "ghcr.io/example/archlinux:base-20261220@sha256:" + "a".repeat(64),
      "localhost:5000/archlinux@sha256:" + "b".repeat(64),
    ]) {
      const rCustom = await runCmd("bash", [
        archScriptPath,
        "--mode", "docker",
        "--tag", "v0.9.1",
        "--bundle-dir", mockBundle,
        "--out-dir", mockOut,
        "--license", path.join(repoRoot, "LICENSE"),
      ], { env: { ...mockEnv, ARCH_IMAGE_REF: customRef } });
      assert.equal(rCustom.status, 0, `P7: custom @sha256-pinned ARCH_IMAGE_REF=${customRef} failed: ${rCustom.stderr}`);
      assert.ok(
        (await fsp.readFile(dockerLog, "utf8")).includes(customRef),
        `P7: custom ARCH_IMAGE_REF=${customRef} override must be forwarded to docker run`,
      );
    }

    // Floating :latest, tag-only, host:port without @sha256, truncated digests, & invalid refs MUST fail closed
    for (const badRef of [
      "archlinux:latest",
      "ghcr.io/org/archlinux:latest",
      "archlinux:latest@sha256:" + "c".repeat(64),
      "localhost:5000/archlinux",
      "archlinux:base-20261220",
      "archlinux@sha256:deadbeef",
      "@sha256:" + "d".repeat(64),
      "archlinux",
      "archlinux:base bad@sha256:" + "e".repeat(64),
    ]) {
      await fsp.rm(dockerLog, { force: true });
      const rBad = await runCmd("bash", [
        archScriptPath,
        "--mode", "docker",
        "--tag", "v0.9.1",
        "--bundle-dir", mockBundle,
        "--out-dir", mockOut,
        "--license", path.join(repoRoot, "LICENSE"),
      ], { env: { ...mockEnv, ARCH_IMAGE_REF: badRef } });
      assert.notEqual(rBad.status, 0, `P7: unpinned/invalid ARCH_IMAGE_REF=${JSON.stringify(badRef)} must fail closed`);
      await assert.rejects(
        () => fsp.access(dockerLog),
        `P7: rejected ARCH_IMAGE_REF=${JSON.stringify(badRef)} must not invoke docker`,
      );
    }

    // Malformed ARCH_ARCHIVE_DATE MUST fail closed without invoking docker
    for (const badDate of ["2026-12-20", "latest", "../2026/12/20", "2026/12/20;id"]) {
      await fsp.rm(dockerLog, { force: true });
      const rBadDate = await runCmd("bash", [
        archScriptPath,
        "--mode", "docker",
        "--tag", "v0.9.1",
        "--bundle-dir", mockBundle,
        "--out-dir", mockOut,
        "--license", path.join(repoRoot, "LICENSE"),
      ], { env: { ...mockEnv, ARCH_ARCHIVE_DATE: badDate } });
      assert.notEqual(rBadDate.status, 0, `P7: invalid ARCH_ARCHIVE_DATE=${JSON.stringify(badDate)} must fail closed`);
      await assert.rejects(
        () => fsp.access(dockerLog),
        `P7: rejected ARCH_ARCHIVE_DATE=${JSON.stringify(badDate)} must not invoke docker`,
      );
    }
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: P6 deploy-docs-firebase.yml fail-closed release refresh & P7 build_arch_packages.sh @sha256 digest + dated Arch archive");
}

console.log("ALL_CI_SUPPLY_CHAIN_P7_P8_P14_TESTS_PASSED");
