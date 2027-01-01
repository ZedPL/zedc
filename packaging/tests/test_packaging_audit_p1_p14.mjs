#!/usr/bin/env node
// Empirical verification suite for Packaging, CI, & Installer Audit fixes:
// P1, P2, P4, P5, P6, P8, P9, P10, P11, P12, P13, P14.
import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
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
// P1, P2, P9, P14 (release.yml YAML + structure checks)
// ============================================================================
{
  const releasePath = path.join(repoRoot, ".github/workflows/release.yml");
  const releaseText = await fsp.readFile(releasePath, "utf8");
  const releaseYaml = parseYamlViaPython(releasePath);

  // P14: Both concurrent Step 1 jobs (cross_os_isa_qemu & build) check docs/RELEASE_NOTES_${TAG_NAME}.md early
  const jobNames = Object.keys(releaseYaml.jobs);
  assert.equal(jobNames[0], "cross_os_isa_qemu", "expected cross_os_isa_qemu to be first job");
  const firstJobSteps = releaseYaml.jobs[jobNames[0]].steps;
  const notesStepIdx = firstJobSteps.findIndex((s) => (s.run || "").includes("docs/RELEASE_NOTES_${TAG_NAME}.md"));
  assert.ok(notesStepIdx > 0 && notesStepIdx <= 2, "P14: first job must check docs/RELEASE_NOTES_${TAG_NAME}.md early");
  const buildNotesIdx = releaseYaml.jobs.build.steps.findIndex((s) => (s.run || "").includes("docs/RELEASE_NOTES_${TAG_NAME}.md"));
  assert.ok(buildNotesIdx > 0 && buildNotesIdx <= 2, "P14: build job must also check docs/RELEASE_NOTES_${TAG_NAME}.md early");

  // P1 & P14: package_channels delegates npm pack + smoke test to reusable script, uploads dist-npm-tarballs/
  const pkgSteps = releaseYaml.jobs.package_channels.steps;
  const packScriptPath = path.join(repoRoot, "packaging/npm/pack_and_smoke_test_npm.sh");
  const packScriptText = await fsp.readFile(packScriptPath, "utf8");
  assert.ok(
    pkgSteps.some((s) => (s.run || "").includes("packaging/npm/pack_and_smoke_test_npm.sh")),
    "P1/P14: package_channels must delegate npm packing & smoke testing to packaging/npm/pack_and_smoke_test_npm.sh",
  );
  assert.ok(packScriptText.includes("npm pack --pack-destination"), "P1: pack script must pack npm packages via npm pack");
  assert.ok(
    packScriptText.includes("node_modules/.bin/zedc") && packScriptText.includes("--version"),
    "P1: pack script must include pre-publish smoke test running zedc --version from installed .tgz",
  );
  const uploadStep = pkgSteps.find((s) => (s.uses || "").startsWith("actions/upload-artifact"));
  assert.ok(uploadStep && uploadStep.with.path.includes("dist-npm-tarballs/"), "P1: must upload dist-npm-tarballs/");

  // P2: publish_omarchy has permissions: contents: write
  assert.equal(
    releaseYaml.jobs.publish_omarchy.permissions?.contents,
    "write",
    "P2: publish_omarchy must have permissions: contents: write",
  );

  // P9 & P14: publish_npm delegates idempotent tarball publishing to reusable script; publish_pypi sets skip-existing: true
  const npmPubRun = releaseYaml.jobs.publish_npm.steps.map((s) => s.run || "").join("\n");
  const pubScriptPath = path.join(repoRoot, "packaging/npm/publish_npm_tarballs.sh");
  const pubScriptText = await fsp.readFile(pubScriptPath, "utf8");
  assert.ok(
    npmPubRun.includes("packaging/npm/publish_npm_tarballs.sh bundle/dist-npm-tarballs"),
    "P1/P14: publish_npm must delegate to packaging/npm/publish_npm_tarballs.sh on packed tarballs",
  );
  assert.ok(pubScriptText.includes('npm view "${pkg}@${ver}" version'), "P9: publish script must check npm view before publishing");
  assert.ok(pubScriptText.includes("${TARBALLS_DIR}/platforms"), "P1: publish script must publish packed platform .tgz tarballs");

  const pypiStep = releaseYaml.jobs.publish_pypi.steps.find((s) => (s.uses || "").startsWith("pypa/gh-action-pypi-publish"));
  assert.equal(pypiStep?.with?.["skip-existing"], true, "P9: publish_pypi must set skip-existing: true");
  assert.ok(releaseText.length > 0);
  console.log("PASS: P1/P2/P9/P14 release.yml checks");
}

// ============================================================================
// P1 & P5: Build npm packages, pack .tgz preserving 0755, smoke-test install,
// and empirically verify SIGINT/SIGTERM/exit-code handling in npm CLI launcher
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p1-p5-"));
  try {
    const binariesRoot = path.join(tmpDir, "extracted");
    const platforms = [
      { dir: "x86_64-linux", ext: "" },
      { dir: "aarch64-linux", ext: "" },
      { dir: "x86_64-macos", ext: "" },
      { dir: "aarch64-macos", ext: "" },
      { dir: "x86_64-windows", ext: ".exe" },
      { dir: "aarch64-windows", ext: ".exe" },
    ];
    for (const p of platforms) {
      const binDir = path.join(binariesRoot, p.dir, "bin");
      await fsp.mkdir(binDir, { recursive: true });
      for (const name of ["zedc", "zedi", "zedsh"]) {
        const script = p.ext
          ? "MZ_MOCK_PE"
          : `#!/usr/bin/env sh\necho "${name} 0.9.1"\n`;
        await fsp.writeFile(path.join(binDir, `${name}${p.ext}`), script, { mode: 0o755 });
      }
    }

    const outNpm = path.join(tmpDir, "dist-npm");
    execFileSync("node", [path.join(repoRoot, "packaging/npm/build_npm_packages.mjs"), "v0.9.1", binariesRoot, outNpm], {
      stdio: "pipe",
    });

    // Pack into .tgz tarballs and verify 0755 mode is preserved in tarball
    const tgzPlatforms = path.join(tmpDir, "tarballs/platforms");
    const tgzCli = path.join(tmpDir, "tarballs/cli");
    await fsp.mkdir(tgzPlatforms, { recursive: true });
    await fsp.mkdir(tgzCli, { recursive: true });

    const hostPlatDir = process.platform === "linux" && process.arch === "arm64"
      ? "pkg-cli-linux-arm64"
      : "pkg-cli-linux-x64";
    const platTgzName = execFileSync("npm", ["pack", "--pack-destination", tgzPlatforms], {
      cwd: path.join(outNpm, hostPlatDir),
      encoding: "utf8",
    }).trim().split("\n").pop();
    const cliTgzName = execFileSync("npm", ["pack", "--pack-destination", tgzCli], {
      cwd: path.join(outNpm, "cli"),
      encoding: "utf8",
    }).trim().split("\n").pop();

    const platTgz = path.join(tgzPlatforms, platTgzName);
    const cliTgz = path.join(tgzCli, cliTgzName);

    const tarList = execFileSync("tar", ["-tvzf", platTgz], { encoding: "utf8" });
    for (const bin of ["zedc", "zedi", "zedsh"]) {
      const line = tarList.split("\n").find((l) => l.endsWith(`package/bin/${bin}`));
      assert.ok(line && line.startsWith("-rwxr-xr-x"), `P1: expected 0755 mode for ${bin} in .tgz, got: ${line}`);
    }

    // Smoke-test installing packed .tgz tarballs into a temp dir and running zedc --version
    const smokeDir = path.join(tmpDir, "smoke");
    await fsp.mkdir(smokeDir, { recursive: true });
    execFileSync("npm", ["--prefix", smokeDir, "install", "--no-audit", "--no-fund", "--omit=optional", platTgz, cliTgz], {
      stdio: "pipe",
    });
    for (const bin of ["zedc", "zedi", "zedsh"]) {
      const out = execFileSync(path.join(smokeDir, "node_modules/.bin", bin), ["--version"], { encoding: "utf8" }).trim();
      assert.equal(out, `${bin} 0.9.1`, `P1: smoke test output mismatch for ${bin}`);
    }
    console.log("PASS: P1 npm pack 0755 mode & pre-publish .tgz smoke test");

    // P5: Empirical SIGINT test on installed launcher!
    // Replace installed platform zedsh binary with a script that traps SIGINT,
    // prints CAUGHT_SIGINT, and exits 0 (just like an interactive shell on Ctrl-C).
    const hostPkgName = hostPlatDir.replace("pkg-", "@zedpl/");
    const installedZedsh = path.join(smokeDir, "node_modules", hostPkgName, "bin", "zedsh");
    await fsp.writeFile(
      installedZedsh,
      [
        "#!/usr/bin/env bash",
        "caught=0",
        "trap 'caught=1; echo CAUGHT_SIGINT' INT",
        "echo READY",
        "for i in $(seq 1 50); do",
        "  if [ \"$caught\" -eq 1 ]; then break; fi",
        "  sleep 0.05",
        "done",
        "if [ \"$caught\" -eq 1 ]; then exit 0; else exit 99; fi",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );

    const launcherPath = path.join(smokeDir, "node_modules/.bin/zedsh");
    const sigintResult = await new Promise((resolve, reject) => {
      // Spawn in its own process group (detached: true) so we can deliver SIGINT
      // to the entire foreground process group (-pid), simulating terminal Ctrl-C!
      const child = spawn(launcherPath, [], {
        detached: true,
        stdio: ["ignore", "pipe", "pipe"],
      });
      let stdout = "";
      let stderr = "";
      let sent = false;
      child.stdout.on("data", (d) => {
        stdout += d.toString();
        if (!sent && stdout.includes("READY")) {
          sent = true;
          // Send SIGINT to the process group (both launcher and zedsh!)
          process.kill(-child.pid, "SIGINT");
        }
      });
      child.stderr.on("data", (d) => { stderr += d.toString(); });
      child.on("error", reject);
      child.on("close", (code, signal) => resolve({ code, signal, stdout, stderr }));
    });
    assert.equal(sigintResult.code, 0, `P5: launcher must survive SIGINT and exit 0 with child; got code=${sigintResult.code} sig=${sigintResult.signal} stderr=${sigintResult.stderr}`);
    assert.ok(sigintResult.stdout.includes("CAUGHT_SIGINT"), `P5: child must receive SIGINT; stdout=${sigintResult.stdout}`);

    // P5b: SIGTERM forwarding & signal re-raise
    await fsp.writeFile(
      installedZedsh,
      "#!/usr/bin/env bash\necho READY\nsleep 10\n",
      { mode: 0o755 },
    );
    const sigtermResult = await new Promise((resolve, reject) => {
      const child = spawn(launcherPath, [], { stdio: ["ignore", "pipe", "pipe"] });
      let stdout = "";
      let sent = false;
      child.stdout.on("data", (d) => {
        stdout += d.toString();
        if (!sent && stdout.includes("READY")) {
          sent = true;
          child.kill("SIGTERM");
        }
      });
      child.on("error", reject);
      child.on("close", (code, signal) => resolve({ code, signal }));
    });
    assert.equal(sigtermResult.signal, "SIGTERM", `P5: launcher must forward SIGTERM and re-raise SIGTERM; got ${JSON.stringify(sigtermResult)}`);

    // P5c: Non-zero exit code propagation
    await fsp.writeFile(installedZedsh, "#!/usr/bin/env sh\nexit 37\n", { mode: 0o755 });
    const exitResult = await runCmd(launcherPath, []);
    assert.equal(exitResult.status, 37, "P5: launcher must exit with child exit code");
    console.log("PASS: P5 npm CLI launcher SIGINT ignore, SIGTERM forward/re-raise & exit code");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// P4: PyPI wheels use manylinux_2_34 & INSTALL.md documents glibc 2.34
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p4-"));
  try {
    const binariesRoot = path.join(tmpDir, "extracted");
    for (const p of [
      { dir: "x86_64-linux", ext: "" },
      { dir: "aarch64-linux", ext: "" },
      { dir: "x86_64-macos", ext: "" },
      { dir: "aarch64-macos", ext: "" },
      { dir: "x86_64-windows", ext: ".exe" },
      { dir: "aarch64-windows", ext: ".exe" },
    ]) {
      const binDir = path.join(binariesRoot, p.dir, "bin");
      await fsp.mkdir(binDir, { recursive: true });
      for (const name of ["zedc", "zedi", "zedsh"]) {
        await fsp.writeFile(path.join(binDir, `${name}${p.ext}`), "mock", { mode: 0o755 });
      }
    }
    const outPypi = path.join(tmpDir, "dist-pypi");
    execFileSync("node", [path.join(repoRoot, "packaging/pypi/build_wheels.mjs"), "v0.9.1", binariesRoot, outPypi], {
      stdio: "pipe",
    });
    const wheels = await fsp.readdir(outPypi);
    assert.ok(wheels.includes("zedpl-0.9.1-py3-none-manylinux_2_34_x86_64.whl"), "P4: missing manylinux_2_34_x86_64 wheel");
    assert.ok(wheels.includes("zedpl-0.9.1-py3-none-manylinux_2_34_aarch64.whl"), "P4: missing manylinux_2_34_aarch64 wheel");
    assert.ok(!wheels.some((w) => w.includes("manylinux_2_17") || w.includes("manylinux2014")), "P4: old manylinux_2_17/2014 tag must not be used");

    // Verify WHEEL metadata inside the zip
    const wheelMeta = execFileSync(
      "unzip",
      ["-p", path.join(outPypi, "zedpl-0.9.1-py3-none-manylinux_2_34_x86_64.whl"), "zedpl-0.9.1.dist-info/WHEEL"],
      { encoding: "utf8" },
    );
    assert.ok(wheelMeta.includes("Tag: py3-none-manylinux_2_34_x86_64"), "P4: WHEEL metadata must declare manylinux_2_34_x86_64");

    // Verify packaging/pypi/verify_wheels.mjs passes on the built wheels
    execFileSync("node", [path.join(repoRoot, "packaging/pypi/verify_wheels.mjs"), "v0.9.1", outPypi], {
      stdio: "pipe",
    });

    const installMd = await fsp.readFile(path.join(repoRoot, "INSTALL.md"), "utf8");
    assert.ok(installMd.includes("glibc 2.34"), "P4: INSTALL.md must document minimum glibc 2.34");
    console.log("PASS: P4 manylinux_2_34 wheels, verify_wheels.mjs & INSTALL.md glibc 2.34 docs");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// P8: cross-os-isa-syscalls.yml triggers & dynamic version
// ============================================================================
{
  const wfPath = path.join(repoRoot, ".github/workflows/cross-os-isa-syscalls.yml");
  const wfText = await fsp.readFile(wfPath, "utf8");
  const wfYaml = parseYamlViaPython(wfPath);
  // PyYAML parses unquoted `on:` as boolean True
  const onBlock = wfYaml.on || wfYaml.true;
  assert.ok(Array.isArray(onBlock?.schedule) && onBlock.schedule.length > 0 && onBlock.schedule[0].cron, "P8: must have nightly schedule cron");
  assert.ok(onBlock?.pull_request?.paths?.includes("zed/backend/**"), "P8: must trigger on zed/backend/**");
  assert.ok(onBlock?.pull_request?.paths?.includes("zed/prelude/rt_core/**"), "P8: must trigger on zed/prelude/rt_core/**");
  assert.ok(onBlock?.pull_request?.paths?.includes("zed/selfhost/codegen/rt_zero_shim/**"), "P8: must trigger on zed/selfhost/codegen/rt_zero_shim/**");
  assert.ok(onBlock?.pull_request?.paths?.includes("zed/selfhost/stage1_driver/**"), "P8: must trigger on zed/selfhost/stage1_driver/**");
  assert.ok(onBlock?.pull_request?.paths?.includes("zed/selfhost/zedc_full/zero_shim_cli_bridge.zed"), "P8: must trigger on zero_shim_cli_bridge.zed");
  assert.ok(
    !(onBlock?.pull_request?.paths || []).some((p) => p.includes("rt_" + "shim") || p.includes("mcp_tty_" + "bridge")),
    "P8: pull_request.paths must not retain deleted legacy C-shim paths",
  );
  assert.ok(!wfText.includes("v0.9.1"), "P8: must not hardcode v0.9.1");
  console.log("PASS: P8 cross-os-isa-syscalls.yml triggers & dynamic version");
}

// ============================================================================
// P10 & P11: preremove.sh (rpm upgrade vs uninstall, deb remove) &
// postinstall.sh / COPR %post / Dockerfile missing-trailing-newline guard
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p10-p11-"));
  try {
    const shellsFile = path.join(tmpDir, "shells");
    const postinstall = path.join(repoRoot, "packaging/scripts/postinstall.sh");
    const preremove = path.join(repoRoot, "packaging/scripts/preremove.sh");

    // P11: Missing trailing newline in /etc/shells (e.g. /bin/fish without LF must never become /bin/fish/usr/bin/zedsh)
    await fsp.writeFile(shellsFile, "/bin/sh\n/bin/fish", "utf8"); // NO trailing newline!
    const rPostFish = await runCmd("sh", [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rPostFish.status, 0, `P11: postinstall failed on /bin/fish fixture: ${rPostFish.stderr}`);
    const afterFish = await fsp.readFile(shellsFile, "utf8");
    assert.equal(
      afterFish,
      "/bin/sh\n/bin/fish\n/usr/bin/zedsh\n",
      `P11: /bin/fish without trailing LF must not concatenate with /usr/bin/zedsh; got ${JSON.stringify(afterFish)}`,
    );

    // P11: Empty /etc/shells should not get a leading blank line
    await fsp.writeFile(shellsFile, "", "utf8");
    const rPostEmpty = await runCmd("sh", [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rPostEmpty.status, 0, `P11: postinstall failed on empty fixture: ${rPostEmpty.stderr}`);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/usr/bin/zedsh\n", "P11: empty /etc/shells must not gain leading blank line");

    // P11: Single-line missing trailing newline in /etc/shells
    await fsp.writeFile(shellsFile, "/bin/sh", "utf8"); // NO trailing newline!
    const rPost = await runCmd("sh", [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rPost.status, 0, `P11: postinstall failed: ${rPost.stderr}`);
    const afterPost = await fsp.readFile(shellsFile, "utf8");
    assert.equal(afterPost, "/bin/sh\n/usr/bin/zedsh\n", `P11: missing newline must be inserted before /usr/bin/zedsh; got ${JSON.stringify(afterPost)}`);

    // P11 idempotency
    const rPost2 = await runCmd("sh", [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rPost2.status, 0);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/bin/sh\n/usr/bin/zedsh\n", "P11: postinstall must be idempotent");

    // P10: RPM upgrade ($1 = 1) must NOT remove /usr/bin/zedsh
    const rRpmUpgrade = await runCmd("sh", [preremove, "1"], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rRpmUpgrade.status, 0);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/bin/sh\n/usr/bin/zedsh\n", "P10: rpm upgrade ($1=1) must preserve /usr/bin/zedsh");

    // P10: DEB upgrade ($1 = upgrade) must NOT remove /usr/bin/zedsh
    const rDebUpgrade = await runCmd("sh", [preremove, "upgrade"], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rDebUpgrade.status, 0);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/bin/sh\n/usr/bin/zedsh\n", "P10: deb upgrade must preserve /usr/bin/zedsh");

    // P10: Empty $1 or multi-version rpm upgrade ($1 = 2) must NOT remove /usr/bin/zedsh
    const rNoArg = await runCmd("sh", [preremove], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rNoArg.status, 0);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/bin/sh\n/usr/bin/zedsh\n", "P10: empty $1 must preserve /usr/bin/zedsh");
    const rRpm2 = await runCmd("sh", [preremove, "2"], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rRpm2.status, 0);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/bin/sh\n/usr/bin/zedsh\n", "P10: rpm upgrade ($1=2) must preserve /usr/bin/zedsh");

    // P10: RPM uninstall ($1 = 0) MUST remove /usr/bin/zedsh
    const rRpmUninstall = await runCmd("sh", [preremove, "0"], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rRpmUninstall.status, 0);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/bin/sh\n", "P10: rpm uninstall ($1=0) must remove /usr/bin/zedsh");

    // Re-add and test DEB remove ($1 = remove)
    await runCmd("sh", [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    const rDebRemove = await runCmd("sh", [preremove, "remove"], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rDebRemove.status, 0);
    assert.equal(await fsp.readFile(shellsFile, "utf8"), "/bin/sh\n", "P10: deb remove must remove /usr/bin/zedsh");

    // P11: COPR spec & Dockerfile checks
    const specText = await fsp.readFile(path.join(repoRoot, "packaging/copr/zedpl.spec.tmpl"), "utf8");
    assert.ok(specText.includes("tail -c 1 /etc/shells | wc -l"), "P11: COPR %post must check missing trailing newline");

    const dockerText = await fsp.readFile(path.join(repoRoot, "packaging/Dockerfile"), "utf8");
    assert.ok(dockerText.includes("tail -c 1 /etc/shells | wc -l"), "P11: Dockerfile must check missing trailing newline");
    assert.ok(!dockerText.includes("ZED_VERSION=0.0.1"), "P14: Dockerfile must not default ZED_VERSION=0.0.1");
    assert.ok(dockerText.includes('test -n "${ZED_VERSION}"'), "P14: Dockerfile must fail if ZED_VERSION is unset");
    console.log("PASS: P10 preremove.sh & P11 /etc/shells trailing newline + P14 Dockerfile");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// P12 & P13: install.sh & install.ps1 hardening + byte-identity
// ============================================================================
{
  const pkgSh = await fsp.readFile(path.join(repoRoot, "packaging/install.sh"), "utf8");
  const siteSh = await fsp.readFile(path.join(repoRoot, "docs/site/install.sh"), "utf8");
  assert.equal(pkgSh, siteSh, "P12: packaging/install.sh and docs/site/install.sh must be byte-identical");
  assert.ok(pkgSh.includes("main() {"), "P12: install.sh must wrap body in main()");
  assert.equal(pkgSh.trimEnd().split("\n").pop(), 'main "$@"', 'P12: install.sh last line must call main "$@"');
  assert.ok(pkgSh.includes("need_cmd xz"), "P12: install.sh must check need_cmd xz");
  assert.ok(!/\bTMPDIR=/.test(pkgSh), "P12: install.sh must not clobber TMPDIR");
  assert.ok(pkgSh.includes("ZED_TMPDIR="), "P12: install.sh must use ZED_TMPDIR");

  const pkgPs1 = await fsp.readFile(path.join(repoRoot, "packaging/install.ps1"), "utf8");
  const sitePs1 = await fsp.readFile(path.join(repoRoot, "docs/site/install.ps1"), "utf8");
  assert.equal(pkgPs1, sitePs1, "P13: packaging/install.ps1 and docs/site/install.ps1 must be byte-identical");
  assert.ok(pkgPs1.includes('$Version.StartsWith("v")'), "P13: install.ps1 must normalize missing v prefix");
  assert.ok(!pkgPs1.includes('-notlike "*$InstallDir*"'), "P13: install.ps1 must not use substring -notlike PATH check");
  assert.ok(pkgPs1.includes("DoNotExpandEnvironmentNames"), "P13/P15: install.ps1 must read User PATH with DoNotExpandEnvironmentNames");
  assert.ok(pkgPs1.includes('CreateSubKey("Environment")'), "P15: install.ps1 must use CreateSubKey(\"Environment\")");
  assert.ok(pkgPs1.includes("ExpandEnvironmentVariables"), "P15: install.ps1 must expand variables when comparing PATH entries");
  assert.ok(pkgPs1.includes('$EnvKey.SetValue("Path", $NewPath, $WriteKind)'), "P15: install.ps1 must write Path via RegistryKey.SetValue preserving ExpandString");
  assert.ok(!/SetEnvironmentVariable\(\s*"Path"/i.test(pkgPs1), "P15: install.ps1 must not call SetEnvironmentVariable(\"Path\", ...)");
  assert.ok(pkgPs1.includes("-split ';'"), "P13: install.ps1 must split PATH on ';'");
  assert.ok(
    pkgPs1.includes("$LASTEXITCODE -ne 0") || (pkgPs1.includes("$ExitCode = $LASTEXITCODE") && pkgPs1.includes("$ExitCode -ne 0")),
    "P13: install.ps1 must check native $LASTEXITCODE",
  );

  // Empirical P12 test: ZED_VERSION=0.9.1 (without v) normalizes to v0.9.1,
  // and broken zedc --version fails closed with glibc 2.34 note on Linux!
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-p12-"));
  try {
    const osName = process.platform === "darwin" ? "macos" : "linux";
    const archName = process.arch === "arm64" ? "aarch64" : "x86_64";
    const target = `${archName}-${osName}`;
    const ver = "v0.9.1";
    const archiveName = `zedpl-${ver}-${target}.tar.xz`;

    async function makeArchive(sub, scripts) {
      const root = path.join(tmpDir, sub);
      const binDir = path.join(root, `zedpl-${ver}-${target}/bin`);
      await fsp.mkdir(binDir, { recursive: true });
      for (const [name, content] of Object.entries(scripts)) {
        await fsp.writeFile(path.join(binDir, name), content, { mode: 0o755 });
      }
      const outArc = path.join(tmpDir, `${sub}.tar.xz`);
      execFileSync("tar", ["-cJf", outArc, "-C", root, `zedpl-${ver}-${target}`]);
      return fsp.readFile(outArc);
    }

    const goodArc = await makeArchive("good", {
      zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
      zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
      zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
    });
    const badZedcArc = await makeArchive("bad", {
      zedc: "#!/usr/bin/env sh\nexit 127\n",
      zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
      zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
    });

    await withServer((req, res) => {
      if (req.url === `/good/${archiveName}`) {
        res.writeHead(200);
        res.end(goodArc);
      } else if (req.url === "/good/SHA256SUMS.txt") {
        res.writeHead(200);
        res.end(`${sha256Hex(goodArc)}  ${archiveName}\n`);
      } else if (req.url === `/bad/${archiveName}`) {
        res.writeHead(200);
        res.end(badZedcArc);
      } else if (req.url === "/bad/SHA256SUMS.txt") {
        res.writeHead(200);
        res.end(`${sha256Hex(badZedcArc)}  ${archiveName}\n`);
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      const installDir = path.join(tmpDir, "bin");
      // Pass ZED_VERSION=0.9.1 WITHOUT leading 'v'
      const rOk = await runCmd(path.join(repoRoot, "packaging/install.sh"), [], {
        env: {
          ...process.env,
          HOME: tmpDir,
          ZED_VERSION: "0.9.1",
          ZED_INSTALL_DIR: installDir,
          ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        },
      });
      assert.equal(rOk.status, 0, `P12: install.sh failed with ZED_VERSION=0.9.1: ${rOk.stderr}`);
      assert.equal(rOk.stdout.trim(), "zedc 0.9.1");

      // Fail-closed on broken zedc --version with glibc 2.34 note on Linux
      const rBad = await runCmd(path.join(repoRoot, "packaging/install.sh"), [], {
        env: {
          ...process.env,
          HOME: tmpDir,
          ZED_VERSION: "0.9.1",
          ZED_INSTALL_DIR: installDir,
          ZED_DOWNLOAD_BASE_URL: `${baseUrl}/bad`,
        },
      });
      assert.notEqual(rBad.status, 0, "P12: install.sh must fail closed when zedc --version fails");
      if (process.platform === "linux") {
        assert.ok(rBad.stderr.includes("glibc 2.34"), `P12: expected glibc 2.34 note on Linux, got: ${rBad.stderr}`);
      }
    });
    console.log("PASS: P12 & P13 install.sh / install.ps1 hardening & empirical checks");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// P14: mise-asdf/bin/list-all sorts pre-releases BEFORE finals
// ============================================================================
{
  const listAllBin = path.join(repoRoot, "packaging/mise-asdf/bin/list-all");
  await withServer((req, res) => {
    res.writeHead(200, { "Content-Type": "application/json" });
    res.end(JSON.stringify([
      { tag_name: "v0.9.1", draft: false },
      { tag_name: "v0.9.1-rc2", draft: false },
      { tag_name: "v0.9.1-rc1", draft: false },
      { tag_name: "v0.9.0", draft: false },
      { tag_name: "v0.10.0", draft: false },
      { tag_name: "v0.10.0-alpha.1", draft: false },
    ]));
  }, async (baseUrl) => {
    const r = await runCmd(listAllBin, [], {
      env: { ...process.env, ZED_RELEASES_API_URL: `${baseUrl}/releases` },
    });
    assert.equal(r.status, 0, `P14: list-all failed: ${r.stderr}`);
    assert.deepEqual(
      r.stdout.trim().split("\n"),
      ["0.9.0", "0.9.1-rc1", "0.9.1-rc2", "0.9.1", "0.10.0-alpha.1", "0.10.0"],
      "P14: pre-releases must sort before final releases",
    );
    console.log("PASS: P14 mise-asdf list-all pre-release version ordering");
  });
}

// ============================================================================
// PK1: flake.nix stages from dist/stage/.../bin/{zedc,zedi,zedsh} & pins bootstrap
// ============================================================================
{
  const flakeText = await fsp.readFile(path.join(repoRoot, "flake.nix"), "utf8");
  const buildShText = await fsp.readFile(path.join(repoRoot, "scripts/build_pure_zed_release.sh"), "utf8");
  assert.ok(flakeText.includes("pkgs.fetchurl"), "PK1: flake.nix must fetch pinned bootstrap via pkgs.fetchurl");
  assert.ok(flakeText.includes("bootstrapHashes"), "PK1: flake.nix must declare pinned bootstrapHashes");
  assert.ok(flakeText.includes('--stage-dir "$PWD/dist/stage/zedpl-${releaseTag}-${targetId}"'), "PK1: flake.nix must pass --stage-dir");
  assert.ok(flakeText.includes('stage_bin="$PWD/dist/stage/zedpl-${releaseTag}-${targetId}/bin"'), "PK1: flake.nix must install from staged bin dir");
  assert.ok(!flakeText.includes('cp "$PWD/dist/out/zedc"'), "PK1: flake.nix must not copy missing dist/out/zedc");
  const tagMatch = flakeText.match(/bootstrapTag\s*=\s*"([^"]+)"/);
  assert.ok(tagMatch, "PK1: flake.nix must define bootstrapTag");
  const bootTagEsc = tagMatch[1].replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  for (const tgt of ["x86_64-linux", "aarch64-linux", "x86_64-macos", "aarch64-macos"]) {
    const m = buildShText.match(new RegExp(`${bootTagEsc}:${tgt}\\)\\s+echo "([0-9a-f]{64})"`));
    assert.ok(m && flakeText.includes(m[1]), `PK1: flake.nix must pin ${tgt} bootstrap SHA-256 for ${tagMatch[1]}`);
  }
  console.log("PASS: PK1 flake.nix staged bin install & pinned bootstrap");
}

// ============================================================================
// PK2: mise-asdf/bin/install private temp file, fail-closed curl/truncation,
//      and verification of installed zedc/zedi/zedsh commands
// ============================================================================
{
  const installBin = path.join(repoRoot, "packaging/mise-asdf/bin/install");
  const installSrc = await fsp.readFile(installBin, "utf8");
  assert.ok(installSrc.includes("chmod 0700") && installSrc.includes("chmod 0600"), "PK2: mise install must restrict temp dir/file modes");
  assert.ok(!installSrc.includes("| sh"), "PK2: mise install must not pipe curl directly into sh");

  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pk2-audit-"));
  try {
    const fullMock = [
      "#!/usr/bin/env sh",
      "set -eu",
      'mkdir -p "$ZED_INSTALL_DIR"',
      "for b in zedc zedi zedsh; do",
      '  printf "#!/usr/bin/env sh\\necho \\"%s %s\\"\\n" "$b" "$ZED_VERSION" > "$ZED_INSTALL_DIR/$b"',
      '  chmod 0755 "$ZED_INSTALL_DIR/$b"',
      "done",
      "",
    ].join("\n");
    const partialMock = [
      "#!/usr/bin/env sh",
      "set -eu",
      'mkdir -p "$ZED_INSTALL_DIR"',
      "for b in zedc zedi; do",
      '  printf "#!/usr/bin/env sh\\necho \\"%s %s\\"\\n" "$b" "$ZED_VERSION" > "$ZED_INSTALL_DIR/$b"',
      '  chmod 0755 "$ZED_INSTALL_DIR/$b"',
      "done",
      "",
    ].join("\n");
    const truncatedMock = "#!/usr/bin/env sh\nif true; then\n  echo truncated\n";
    const fullSha = sha256Hex(Buffer.from(fullMock, "utf8"));

    await withServer((req, res) => {
      if (req.url === "/full.sh") {
        res.writeHead(200);
        res.end(fullMock);
      } else if (req.url === "/partial.sh") {
        res.writeHead(200);
        res.end(partialMock);
      } else if (req.url === "/truncated.sh") {
        res.writeHead(200);
        res.end(truncatedMock);
      } else if (req.url === "/empty.sh") {
        res.writeHead(200);
        res.end("");
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      const r404 = await runCmd(installBin, [], {
        env: { ...process.env, ASDF_INSTALL_VERSION: "0.9.1", ASDF_INSTALL_PATH: path.join(tmpDir, "p404"), ZED_INSTALLER_URL: `${baseUrl}/404.sh` },
      });
      assert.notEqual(r404.status, 0, "PK2: must fail closed on HTTP 404");

      const rEmpty = await runCmd(installBin, [], {
        env: { ...process.env, ASDF_INSTALL_VERSION: "0.9.1", ASDF_INSTALL_PATH: path.join(tmpDir, "pempty"), ZED_INSTALLER_URL: `${baseUrl}/empty.sh` },
      });
      assert.notEqual(rEmpty.status, 0, "PK2: must fail closed on empty download");

      const rTrunc = await runCmd(installBin, [], {
        env: { ...process.env, ASDF_INSTALL_VERSION: "0.9.1", ASDF_INSTALL_PATH: path.join(tmpDir, "ptrunc"), ZED_INSTALLER_URL: `${baseUrl}/truncated.sh` },
      });
      assert.notEqual(rTrunc.status, 0, "PK2: must fail closed on truncated script");

      const rPartial = await runCmd(installBin, [], {
        env: { ...process.env, ASDF_INSTALL_VERSION: "0.9.1", ASDF_INSTALL_PATH: path.join(tmpDir, "ppartial"), ZED_INSTALLER_URL: `${baseUrl}/partial.sh` },
      });
      assert.notEqual(rPartial.status, 0, "PK2: must fail closed when installed zedsh command is missing");

      const okPath = path.join(tmpDir, "pok");
      const rOk = await runCmd(installBin, [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: okPath,
          ZED_INSTALLER_URL: `${baseUrl}/full.sh`,
          ZED_INSTALLER_SHA256: fullSha,
          ZED_VERIFY_INSTALLED_BINS: "1",
        },
      });
      assert.equal(rOk.status, 0, `PK2: valid mise install failed: ${rOk.stderr}`);
      for (const bin of ["zedc", "zedi", "zedsh"]) {
        const out = execFileSync(path.join(okPath, "bin", bin), ["--version"], { encoding: "utf8" }).trim();
        assert.equal(out, `${bin} v0.9.1`, `PK2: verified output mismatch for ${bin}`);
      }
    });
    console.log("PASS: PK2 mise-asdf private temp file, fail-closed curl/truncation & installed command verification");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// PK3: install.sh verifies all 3 binaries & staged --version BEFORE atomic swap
//      so missing or broken 3rd binary (zedsh) NEVER leaves mixed versions
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pk3-audit-"));
  try {
    const osName = process.platform === "darwin" ? "macos" : "linux";
    const archName = process.arch === "arm64" ? "aarch64" : "x86_64";
    const target = `${archName}-${osName}`;
    const ver = "v0.9.1";
    const archiveName = `zedpl-${ver}-${target}.tar.xz`;

    async function makeArchive(sub, scripts) {
      const root = path.join(tmpDir, sub);
      const binDir = path.join(root, `zedpl-${ver}-${target}/bin`);
      await fsp.mkdir(binDir, { recursive: true });
      for (const [name, content] of Object.entries(scripts)) {
        await fsp.writeFile(path.join(binDir, name), content, { mode: 0o755 });
      }
      const outArc = path.join(tmpDir, `${sub}.tar.xz`);
      execFileSync("tar", ["-cJf", outArc, "-C", root, `zedpl-${ver}-${target}`]);
      return fsp.readFile(outArc);
    }

    const v1Arc = await makeArchive("v1", {
      zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
      zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
      zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
    });
    const missing3rdArc = await makeArchive("missing_zedsh", {
      zedc: '#!/usr/bin/env sh\necho "zedc 0.9.2"\n',
      zedi: '#!/usr/bin/env sh\necho "zedi 0.9.2"\n',
    });
    const broken3rdArc = await makeArchive("broken_zedsh", {
      zedc: '#!/usr/bin/env sh\necho "zedc 0.9.2"\n',
      zedi: '#!/usr/bin/env sh\necho "zedi 0.9.2"\n',
      zedsh: "#!/usr/bin/env sh\nexit 17\n",
    });

    await withServer((req, res) => {
      const routes = {
        [`/v1/${archiveName}`]: v1Arc,
        "/v1/SHA256SUMS.txt": `${sha256Hex(v1Arc)}  ${archiveName}\n`,
        [`/missing/${archiveName}`]: missing3rdArc,
        "/missing/SHA256SUMS.txt": `${sha256Hex(missing3rdArc)}  ${archiveName}\n`,
        [`/broken/${archiveName}`]: broken3rdArc,
        "/broken/SHA256SUMS.txt": `${sha256Hex(broken3rdArc)}  ${archiveName}\n`,
      };
      if (Object.prototype.hasOwnProperty.call(routes, req.url)) {
        res.writeHead(200);
        res.end(routes[req.url]);
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      const installDir = path.join(tmpDir, "active");
      const installer = path.join(repoRoot, "packaging/install.sh");
      const r1 = await runCmd(installer, [], {
        env: { ...process.env, HOME: tmpDir, ZED_VERSION: ver, ZED_INSTALL_DIR: installDir, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/v1` },
      });
      assert.equal(r1.status, 0, `PK3: baseline install failed: ${r1.stderr}`);

      // Missing 3rd binary (zedsh) must fail before swapping zedc/zedi
      const rMiss = await runCmd(installer, [], {
        env: { ...process.env, HOME: tmpDir, ZED_VERSION: ver, ZED_INSTALL_DIR: installDir, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/missing` },
      });
      assert.notEqual(rMiss.status, 0, "PK3: missing zedsh must fail closed");
      for (const bin of ["zedc", "zedi", "zedsh"]) {
        assert.equal(
          execFileSync(path.join(installDir, bin), ["--version"], { encoding: "utf8" }).trim(),
          `${bin} 0.9.1`,
          `PK3: ${bin} must remain 0.9.1 (no mixed versions after missing 3rd binary)`,
        );
      }

      // Failing staged zedsh --version must fail before swapping zedc/zedi
      const rBrok = await runCmd(installer, [], {
        env: { ...process.env, HOME: tmpDir, ZED_VERSION: ver, ZED_INSTALL_DIR: installDir, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/broken` },
      });
      assert.notEqual(rBrok.status, 0, "PK3: broken staged zedsh --version must fail closed");
      for (const bin of ["zedc", "zedi", "zedsh"]) {
        assert.equal(
          execFileSync(path.join(installDir, bin), ["--version"], { encoding: "utf8" }).trim(),
          `${bin} 0.9.1`,
          `PK3: ${bin} must remain 0.9.1 (no mixed versions after failed staged --version)`,
        );
      }
      const leftover = (await fsp.readdir(installDir)).filter((e) => e.startsWith(".zedpl-stage."));
      assert.deepEqual(leftover, [], "PK3: staging directory must be cleaned up on failure");
    });
    console.log("PASS: PK3 install.sh pre-swap 3-binary + staged --version verification (zero mixed versions)");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// P6: deploy-docs-firebase.yml refreshes API docs & playground WASM from the
//     latest release (or builds/validates fresh) BEFORE npm test & Firebase deploy
// ============================================================================
{
  const wfPath = path.join(repoRoot, ".github/workflows/deploy-docs-firebase.yml");
  const wfText = await fsp.readFile(wfPath, "utf8");
  const wfYaml = parseYamlViaPython(wfPath);
  const deployJob = wfYaml.jobs?.deploy;
  assert.ok(deployJob && Array.isArray(deployJob.steps), "P6: deploy-docs-firebase.yml must define jobs.deploy.steps");

  const steps = deployJob.steps;
  const refreshIdx = steps.findIndex(
    (s) =>
      (s.run || "").includes("scripts/update_docs_site_release.sh") &&
      ((s.run || "").includes("releases/latest") || (s.run || "").includes("gh release")),
  );
  const testIdx = steps.findIndex((s) => (s.run || "").includes("npm test"));
  const deployIdx = steps.findIndex((s) => (s.uses || "").startsWith("FirebaseExtended/action-hosting-deploy@"));

  assert.ok(refreshIdx >= 0, "P6: deploy-docs-firebase.yml must include a latest-release API/playground refresh step");
  assert.ok(testIdx > refreshIdx, "P6: docs refresh step must run BEFORE npm test verification");
  assert.ok(deployIdx > testIdx, "P6: npm test verification must run BEFORE Firebase Hosting deploy");

  const refreshRun = steps[refreshIdx].run || "";
  assert.ok(refreshRun.includes("SHA256SUMS.txt") && refreshRun.includes("sha256sum -c"), "P6: release downloads must verify SHA256SUMS.txt");
  assert.ok(refreshRun.includes("--zedc-bin") && refreshRun.includes("--wasi-wasm"), "P6: refresh step must pass downloaded zedc/wasi artifacts to update_docs_site_release.sh");
  assert.ok(refreshRun.includes("chore/docs-sync-"), "P6: refresh step must support fallback to unmerged release docs-sync branch when release assets are absent");
  assert.ok(
    refreshRun.includes("scripts/update_docs_site_release.sh") && !/update_docs_site_release\.sh[^\n]*\|\|\s*true/.test(refreshRun),
    "P6: refresh step must run update_docs_site_release.sh fail-closed",
  );
  assert.equal(wfYaml.permissions?.contents, "read", "P6: deploy-docs-firebase.yml must keep least-privilege contents: read");
  assert.ok(wfText.length > 0);
  console.log("PASS: P6 deploy-docs-firebase.yml latest-release API/playground freshness guard");
}

console.log("ALL_PACKAGING_AUDIT_P1_P14_TESTS_PASSED");
