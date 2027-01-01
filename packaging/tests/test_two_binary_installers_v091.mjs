#!/usr/bin/env node
// Comprehensive regression suite for the four-standalone-binary release (`zedc` host-only static +
// `zedc-cross` + `zedi` + `zedsh` + orthogonal `libzed_{be,os}_*` backend dynlibs)
// across all 16 packaging installers and channel templates.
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

function makeElfStub(eMachine, isShared = false) {
  const b = Buffer.alloc(64, 0);
  b[0] = 0x7f; b[1] = 0x45; b[2] = 0x4c; b[3] = 0x46; // \x7fELF
  b[4] = 2; // ELFCLASS64
  b[5] = 1; // ELFDATA2LSB
  b[6] = 1; // EV_CURRENT
  b.writeUInt16LE(isShared ? 3 : 2, 16); // ET_DYN or ET_EXEC
  b.writeUInt16LE(eMachine, 18);
  return b;
}

const hostOs = process.platform === "darwin" ? "macos" : "linux";
const hostArch = process.arch === "arm64" ? "aarch64" : "x86_64";
const hostTarget = `${hostArch}-${hostOs}`;
const hostDylibExt = hostOs === "macos" ? ".dylib" : ".so";

const CANONICAL_BACKEND_STEMS = [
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
];

// ============================================================================
// 1. Shell syntax checks & installer mirror byte-identity
// ============================================================================
{
  for (const rel of [
    "packaging/install.sh",
    "docs/site/install.sh",
    "packaging/mise-asdf/bin/install",
  ]) {
    execFileSync("sh", ["-n", path.join(repoRoot, rel)], { stdio: "pipe" });
  }
  for (const rel of [
    "packaging/omarchy/build_arch_packages.sh",
    "packaging/npm/pack_and_smoke_test_npm.sh",
  ]) {
    execFileSync("bash", ["-n", path.join(repoRoot, rel)], { stdio: "pipe" });
  }

  const pkgSh = await fsp.readFile(path.join(repoRoot, "packaging/install.sh"), "utf8");
  const siteSh = await fsp.readFile(path.join(repoRoot, "docs/site/install.sh"), "utf8");
  assert.equal(pkgSh, siteSh, "packaging/install.sh and docs/site/install.sh must be byte-identical");
  assert.ok(
    (/while\s+\[\s*"\$_p"\s*!=\s*"\/"\s*\]/.test(pkgSh) && pkgSh.includes('NORM_INSTALL_DIR="$(normalize_path_lexical "$INSTALL_DIR")"'))
      || /while\s+\[\s*"\$NORM_INSTALL_DIR"\s*!=\s*"\/"\s*\]/.test(pkgSh),
    "install.sh must use a POSIX while loop to strip ALL trailing slashes from INSTALL_DIR",
  );
  assert.ok(pkgSh.includes('ZED_LIB_DIR:-$DEFAULT_BACKENDS_DIR'), "install.sh must support ZED_LIB_DIR override");
  assert.ok(pkgSh.includes('ZED_REQUIRE_BACKENDS'), "install.sh must enforce ZED_REQUIRE_BACKENDS=1");

  const pkgPs1 = await fsp.readFile(path.join(repoRoot, "packaging/install.ps1"), "utf8");
  const sitePs1 = await fsp.readFile(path.join(repoRoot, "docs/site/install.ps1"), "utf8");
  assert.equal(pkgPs1, sitePs1, "packaging/install.ps1 and docs/site/install.ps1 must be byte-identical");
  assert.ok(pkgPs1.includes("zedc-cross.exe"), "install.ps1 must install & verify zedc-cross.exe");
  assert.ok(pkgPs1.includes('lib\\zed\\backends'), "install.ps1 must install backend dynlibs to <prefix>\\lib\\zed\\backends");
  assert.ok(pkgPs1.includes("ZED_LIB_DIR") && pkgPs1.includes("ZED_REQUIRE_BACKENDS"), "install.ps1 must support ZED_LIB_DIR and ZED_REQUIRE_BACKENDS");
  console.log("PASS: 1. Shell syntax & install.{sh,ps1} mirror checks");
}

// ============================================================================
// 2. CRITICAL: Real sandboxed mock-HTTP install.sh test for:
//    - ZED_INSTALL_DIR=/tmp/45n_home/.local/bin
//    - ZED_INSTALL_DIR=/tmp/45n_home/.local/bin/
//    - ZED_INSTALL_DIR=/tmp/45n_home/.local/bin///
//    Proving all 4 bins land in .local/bin/, backends land in .local/lib/zed/backends/,
//    and .local/bin/lib NEVER EXISTS! Also tests ZED_LIB_DIR, ZED_REQUIRE_BACKENDS=1,
//    ZED_REQUIRE_CROSS=1, broken zedc-cross atomic rollback, and transitional 3-bin archives.
// ============================================================================
{
  const sandboxRoot = await fsp.mkdtemp(path.join(os.tmpdir(), "45n_install_test_"));
  const homeBase = `/tmp/45n_home_suite_${process.pid}`;
  try {
    const ver = "v0.9.1";
    const archiveName = `zedpl-${ver}-${hostTarget}.tar.xz`;
    const installer = path.join(repoRoot, "packaging/install.sh");

    async function makeReleaseArchive(sub, { bins, pureRt = true, backends = null }) {
      const root = path.join(sandboxRoot, sub);
      const top = path.join(root, `zedpl-${ver}-${hostTarget}`);
      const binDir = path.join(top, "bin");
      await fsp.mkdir(binDir, { recursive: true });
      for (const [name, body] of Object.entries(bins)) {
        await fsp.writeFile(path.join(binDir, name), body, { mode: 0o755 });
      }
      if (pureRt) {
        await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
        await fsp.writeFile(path.join(top, "lib/zed/rt/libzed_rt_pure.a"), Buffer.from("!<arch>\n"));
        await fsp.writeFile(path.join(top, "lib/zed/rt/zed_start.o"), Buffer.from("PURE_START_OBJ_091"));
      }
      if (backends) {
        const beDir = path.join(top, "lib/zed/backends");
        await fsp.mkdir(beDir, { recursive: true });
        for (const [name, content] of Object.entries(backends)) {
          await fsp.writeFile(path.join(beDir, name), content, { mode: 0o755 });
        }
      }
      const outArc = path.join(sandboxRoot, `${sub}.tar.xz`);
      execFileSync("tar", ["-cJf", outArc, "-C", root, `zedpl-${ver}-${hostTarget}`]);
      return fsp.readFile(outArc);
    }

    const fullV091Arc = await makeReleaseArchive("full_v091", {
      bins: {
        zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
        "zedc-cross": '#!/usr/bin/env sh\necho "zedc-cross 0.9.1"\n',
        zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
        zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
      },
      pureRt: true,
      backends: {
        "libzed_be_x64.so": Buffer.from("DYNLIB_BE_X64_091"),
        "libzed_be_arm64.so": Buffer.from("DYNLIB_BE_ARM64_091"),
        "libzed_os_linux.so": Buffer.from("DYNLIB_OS_LINUX_091"),
      },
    });

    const brokenCrossArc = await makeReleaseArchive("broken_cross", {
      bins: {
        zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
        "zedc-cross": "#!/usr/bin/env sh\nexit 77\n",
        zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
        zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
      },
      pureRt: true,
      backends: {
        "libzed_be_x64.so": Buffer.from("DYNLIB_BE_X64_BROKEN_092"),
      },
    });

    const noBackendsArc = await makeReleaseArchive("no_backends", {
      bins: {
        zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
        "zedc-cross": '#!/usr/bin/env sh\necho "zedc-cross 0.9.1"\n',
        zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
        zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
      },
      pureRt: true,
      backends: null,
    });

    const transitional3BinArc = await makeReleaseArchive("transitional_3bin", {
      bins: {
        zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
        zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
        zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
      },
      pureRt: true,
      backends: null,
    });

    const mixedVersionArc = await makeReleaseArchive("mixed_versions", {
      bins: {
        zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
        zedi: '#!/usr/bin/env sh\necho "zedi 0.9.0"\n',
        zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
      },
    });

    const routes = {
      [`/mixed/${archiveName}`]: mixedVersionArc,
      "/mixed/SHA256SUMS.txt": `${sha256Hex(mixedVersionArc)}  ${archiveName}\n`,
      [`/full/${archiveName}`]: fullV091Arc,
      "/full/SHA256SUMS.txt": `${sha256Hex(fullV091Arc)}  ${archiveName}\n`,
      [`/broken-cross/${archiveName}`]: brokenCrossArc,
      "/broken-cross/SHA256SUMS.txt": `${sha256Hex(brokenCrossArc)}  ${archiveName}\n`,
      [`/no-backends/${archiveName}`]: noBackendsArc,
      "/no-backends/SHA256SUMS.txt": `${sha256Hex(noBackendsArc)}  ${archiveName}\n`,
      [`/transitional/${archiveName}`]: transitional3BinArc,
      "/transitional/SHA256SUMS.txt": `${sha256Hex(transitional3BinArc)}  ${archiveName}\n`,
    };

    await withServer((req, res) => {
      if (Object.prototype.hasOwnProperty.call(routes, req.url)) {
        res.writeHead(200);
        res.end(routes[req.url]);
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      // 2a. Test ALL THREE trailing-slash variants: no slash, single slash, triple slash!
      for (const [label, suffix] of [
        ["no_slash", ""],
        ["single_slash", "/"],
        ["triple_slash", "///"],
      ]) {
        const homeDir = `${homeBase}_${label}`;
        await fsp.rm(homeDir, { recursive: true, force: true });
        try {
          const installDirArg = `${homeDir}/.local/bin${suffix}`;
          const r = await runCmd("sh", [installer], {
            env: {
              ...process.env,
              HOME: homeDir,
              ZED_VERSION: ver,
              ZED_INSTALL_DIR: installDirArg,
              ZED_DOWNLOAD_BASE_URL: `${baseUrl}/full`,
              ZED_REQUIRE_CROSS: "1",
              ZED_REQUIRE_PURE_RT: "1",
              ZED_REQUIRE_BACKENDS: "1",
            },
          });
          assert.equal(r.status, 0, `install.sh failed for ${label} (${installDirArg}): ${r.stderr}`);
          assert.equal(r.stdout.trim(), "zedc 0.9.1");

          const normBinDir = path.join(homeDir, ".local/bin");
          for (const bin of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
            const out = execFileSync(path.join(normBinDir, bin), ["--version"], { encoding: "utf8" }).trim();
            assert.equal(out, `${bin} 0.9.1`, `${label}: wrong --version for ${bin}`);
          }

          // Pure-Zed runtime MUST land in .local/lib/zed/rt/
          const rtDir = path.join(homeDir, ".local/lib/zed/rt");
          assert.equal(
            await fsp.readFile(path.join(rtDir, "libzed_rt_pure.a"), "utf8"),
            "!<arch>\n",
            `${label}: libzed_rt_pure.a missing in .local/lib/zed/rt`,
          );
          assert.equal(
            await fsp.readFile(path.join(rtDir, "zed_start.o"), "utf8"),
            "PURE_START_OBJ_091",
            `${label}: zed_start.o missing in .local/lib/zed/rt`,
          );

          // Backends MUST land in .local/lib/zed/backends/
          const beDir = path.join(homeDir, ".local/lib/zed/backends");
          assert.equal(
            await fsp.readFile(path.join(beDir, "libzed_be_x64.so"), "utf8"),
            "DYNLIB_BE_X64_091",
            `${label}: libzed_be_x64.so missing in .local/lib/zed/backends`,
          );
          assert.equal(
            await fsp.readFile(path.join(beDir, "libzed_os_linux.so"), "utf8"),
            "DYNLIB_OS_LINUX_091",
            `${label}: libzed_os_linux.so missing in .local/lib/zed/backends`,
          );

          // CRITICAL INVARIANT: .local/bin/lib MUST NOT EXIST!
          await assert.rejects(
            () => fsp.access(path.join(normBinDir, "lib")),
            `${label}: .local/bin/lib MUST NOT EXIST!`,
          );
          const leftovers = (await fsp.readdir(normBinDir)).filter((e) => e.startsWith(".zedpl-stage."));
          assert.deepEqual(leftovers, [], `${label}: leftover stage dirs found`);
        } finally {
          await fsp.rm(homeDir, { recursive: true, force: true });
        }
      }

      // 2b. Default ZED_INSTALL_DIR (unset, uses $HOME/.local/bin) + broken zedc-cross atomic rollback!
      const atomicHome = `${homeBase}_atomic`;
      await fsp.rm(atomicHome, { recursive: true, force: true });
      try {
        const cleanEnv = { ...process.env, HOME: atomicHome, ZED_VERSION: ver, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/full` };
        delete cleanEnv.ZED_INSTALL_DIR;
        delete cleanEnv.ZED_LIB_DIR;
        const rGood = await runCmd("sh", [installer], { env: cleanEnv });
        assert.equal(rGood.status, 0, `default HOME install failed: ${rGood.stderr}`);
        await assert.rejects(() => fsp.access(path.join(atomicHome, ".local/bin/lib")), "default HOME install must never create .local/bin/lib");

        // Now install archive with broken zedc-cross --version -> MUST FAIL CLOSED and keep 0.9.1 untouched!
        const rBroken = await runCmd("sh", [installer], {
          env: { ...cleanEnv, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/broken-cross` },
        });
        assert.notEqual(rBroken.status, 0, "broken zedc-cross --version must fail closed");
        for (const bin of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
          assert.equal(
            execFileSync(path.join(atomicHome, ".local/bin", bin), ["--version"], { encoding: "utf8" }).trim(),
            `${bin} 0.9.1`,
            `atomic rollback failed: ${bin} was overwritten after zedc-cross --version failed`,
          );
        }
        assert.equal(
          await fsp.readFile(path.join(atomicHome, ".local/lib/zed/backends/libzed_be_x64.so"), "utf8"),
          "DYNLIB_BE_X64_091",
          "atomic rollback failed: backend dynlib was overwritten after zedc-cross --version failed",
        );
      } finally {
        await fsp.rm(atomicHome, { recursive: true, force: true });
      }

      // 2c. ZED_LIB_DIR override with trailing slashes
      const customHome = `${homeBase}_customlib`;
      await fsp.rm(customHome, { recursive: true, force: true });
      try {
        const customBeDir = path.join(customHome, "custom_backends");
        const rCustom = await runCmd("sh", [installer], {
          env: {
            ...process.env,
            ZED_VERSION: ver,
            ZED_INSTALL_DIR: `${customHome}/prefix/bin///`,
            ZED_LIB_DIR: `${customBeDir}///`,
            ZED_DOWNLOAD_BASE_URL: `${baseUrl}/full`,
            ZED_REQUIRE_BACKENDS: "1",
          },
        });
        assert.equal(rCustom.status, 0, `ZED_LIB_DIR install failed: ${rCustom.stderr}`);
        assert.equal(await fsp.readFile(path.join(customBeDir, "libzed_be_x64.so"), "utf8"), "DYNLIB_BE_X64_091");
        await assert.rejects(() => fsp.access(path.join(customHome, "prefix/bin/lib")));
      } finally {
        await fsp.rm(customHome, { recursive: true, force: true });
      }

      // 2d. ZED_REQUIRE_BACKENDS=1 & ZED_REQUIRE_CROSS=1 fail closed; transitional 3-bin succeeds by default
      const reqHome = `${homeBase}_req`;
      await fsp.rm(reqHome, { recursive: true, force: true });
      try {
        const rNoBe = await runCmd("sh", [installer], {
          env: {
            ...process.env,
            ZED_VERSION: ver,
            ZED_INSTALL_DIR: `${reqHome}/a/bin`,
            ZED_DOWNLOAD_BASE_URL: `${baseUrl}/no-backends`,
            ZED_REQUIRE_BACKENDS: "1",
          },
        });
        assert.notEqual(rNoBe.status, 0, "ZED_REQUIRE_BACKENDS=1 must fail closed when backends are absent");

        const rNoCross = await runCmd("sh", [installer], {
          env: {
            ...process.env,
            ZED_VERSION: ver,
            ZED_INSTALL_DIR: `${reqHome}/b/bin`,
            ZED_DOWNLOAD_BASE_URL: `${baseUrl}/transitional`,
            ZED_REQUIRE_CROSS: "1",
          },
        });
        assert.notEqual(rNoCross.status, 0, "ZED_REQUIRE_CROSS=1 must fail closed when zedc-cross is absent");

        const rMixed = await runCmd("sh", [installer], {
          env: {
            ...process.env,
            ZED_VERSION: ver,
            ZED_INSTALL_DIR: `${reqHome}/mixed/bin`,
            ZED_DOWNLOAD_BASE_URL: `${baseUrl}/mixed`,
          },
        });
        assert.notEqual(rMixed.status, 0, "mixed-version archives must fail before activation");
        assert.match(rMixed.stderr, /zedi --version: expected 0\.9\.1/);

        const rTrans = await runCmd("sh", [installer], {
          env: {
            ...process.env,
            ZED_VERSION: ver,
            ZED_INSTALL_DIR: `${reqHome}/c/bin/`,
            ZED_DOWNLOAD_BASE_URL: `${baseUrl}/transitional`,
          },
        });
        assert.equal(rTrans.status, 0, `transitional 3-bin archive must succeed without ZED_REQUIRE_*: ${rTrans.stderr}`);
      } finally {
        await fsp.rm(reqHome, { recursive: true, force: true });
      }
    });
    console.log("PASS: 2. install.sh mock-HTTP trailing slashes, 4 binaries, backends in .local/lib/zed/backends/, NEVER .local/bin/lib");
  } finally {
    await fsp.rm(sandboxRoot, { recursive: true, force: true });
  }
}

// ============================================================================
// 3. mise / asdf plugin (packaging/mise-asdf/bin/install) end-to-end mock-HTTP
//    using the REAL packaging/install.sh + v0.9.1 4-binary + backend dynlibs archive!
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "45n_mise_"));
  try {
    const ver = "v0.9.1";
    const archiveName = `zedpl-${ver}-${hostTarget}.tar.xz`;
    const installerBytes = await fsp.readFile(path.join(repoRoot, "packaging/install.sh"));
    const installerSha = sha256Hex(installerBytes);

    const root = path.join(tmpDir, "arc_root");
    const top = path.join(root, `zedpl-${ver}-${hostTarget}`);
    await fsp.mkdir(path.join(top, "bin"), { recursive: true });
    await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
    await fsp.mkdir(path.join(top, "lib/zed/backends"), { recursive: true });
    for (const bin of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
      await fsp.writeFile(path.join(top, "bin", bin), `#!/usr/bin/env sh\necho "${bin} 0.9.1"\n`, { mode: 0o755 });
    }
    await fsp.writeFile(path.join(top, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
    await fsp.writeFile(path.join(top, "lib/zed/rt/zed_start.o"), "START_OBJ");
    for (const stem of CANONICAL_BACKEND_STEMS) {
      await fsp.writeFile(path.join(top, `lib/zed/backends/${stem}${hostDylibExt}`), `MISE_${stem}`, { mode: 0o755 });
    }
    const arcPath = path.join(tmpDir, archiveName);
    execFileSync("tar", ["-cJf", arcPath, "-C", root, `zedpl-${ver}-${hostTarget}`]);
    const arcBytes = await fsp.readFile(arcPath);

    await withServer((req, res) => {
      if (req.url === "/install.sh") {
        res.writeHead(200);
        res.end(installerBytes);
      } else if (req.url === `/dl/${archiveName}`) {
        res.writeHead(200);
        res.end(arcBytes);
      } else if (req.url === "/dl/SHA256SUMS.txt") {
        res.writeHead(200);
        res.end(`${sha256Hex(arcBytes)}  ${archiveName}\n`);
      } else {
        res.writeHead(404);
        res.end("not found");
      }
    }, async (baseUrl) => {
      const asdfPath = path.join(tmpDir, "asdf_inst");
      const r = await runCmd(path.join(repoRoot, "packaging/mise-asdf/bin/install"), [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: "0.9.1",
          ASDF_INSTALL_PATH: `${asdfPath}///`,
          ZED_INSTALLER_URL: `${baseUrl}/install.sh`,
          ZED_INSTALLER_SHA256: installerSha,
          ZED_DOWNLOAD_BASE_URL: `${baseUrl}/dl`,
          ZED_REQUIRE_CROSS: "1",
          ZED_REQUIRE_BACKENDS: "1",
        },
      });
      assert.equal(r.status, 0, `mise-asdf install failed: ${r.stderr}`);
      for (const bin of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
        assert.equal(execFileSync(path.join(asdfPath, "bin", bin), ["--version"], { encoding: "utf8" }).trim(), `${bin} 0.9.1`);
      }
      for (const stem of CANONICAL_BACKEND_STEMS) {
        assert.equal(
          await fsp.readFile(path.join(asdfPath, `lib/zed/backends/${stem}${hostDylibExt}`), "utf8"),
          `MISE_${stem}`,
        );
      }
      await assert.rejects(() => fsp.access(path.join(asdfPath, "bin/lib")), "mise-asdf must NEVER create bin/lib");
    });
    console.log("PASS: 3. mise-asdf plugin installs all 4 bins + $ASDF_INSTALL_PATH/lib/zed/backends/");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// 4. render_channel_manifests.mjs + COPR, AUR, Omarchy, Homebrew, Scoop,
//    Chocolatey, nfpm.yaml, flake.nix, Dockerfile, setup-zed/action.yml
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "45n_manifests_"));
  try {
    const sumsPath = path.join(tmpDir, "SHA256SUMS.txt");
    const h = "1".repeat(64);
    const hArm = "2".repeat(64);
    await fsp.writeFile(
      sumsPath,
      [
        `${h}  zedpl-v0.9.1-x86_64-linux.tar.xz`,
        `${hArm}  zedpl-v0.9.1-aarch64-linux.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-macos.tar.xz`,
        `${hArm}  zedpl-v0.9.1-aarch64-macos.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-windows.zip`,
        `${hArm}  zedpl-v0.9.1-aarch64-windows.zip`,
      ].join("\n") + "\n",
    );

    const outChannels = path.join(tmpDir, "dist-channels");
    execFileSync(
      "node",
      [path.join(repoRoot, "packaging/render_channel_manifests.mjs"), "v0.9.1", sumsPath, outChannels, "abc1234"],
      { cwd: repoRoot, stdio: "pipe" },
    );

    // Zero leftover placeholders across ALL rendered files
    async function walkFiles(dir) {
      const res = [];
      for (const ent of await fsp.readdir(dir, { withFileTypes: true })) {
        const full = path.join(dir, ent.name);
        if (ent.isDirectory()) res.push(...(await walkFiles(full)));
        else res.push(full);
      }
      return res;
    }
    const renderedFiles = await walkFiles(outChannels);
    assert.ok(renderedFiles.length >= 9, `expected >= 9 rendered manifest files, got ${renderedFiles.length}`);
    for (const f of renderedFiles) {
      const txt = await fsp.readFile(f, "utf8");
      assert.equal(txt.match(/__[A-Z][A-Z0-9_]+__/g), null, `unexpanded placeholder found in ${f}`);
    }

    // 4a. COPR spec: %{_bindir}/{zedc,zedc-cross,zedi,zedsh} + %{_prefix}/lib/zed/rt/{libzed_rt_pure.a,zed_start.o} + %{_libdir}/zed/backends/
    const coprSpec = await fsp.readFile(path.join(outChannels, "copr/zedpl.spec"), "utf8");
    for (const req of [
      "%{_bindir}/zedc",
      "%{_bindir}/zedc-cross",
      "%{_bindir}/zedi",
      "%{_bindir}/zedsh",
      "%{_libdir}/zed/backends",
      "%{_prefix}/lib/zed/rt/libzed_rt_pure.a",
      "%{_prefix}/lib/zed/rt/zed_start.o",
    ]) {
      assert.ok(coprSpec.includes(req), `COPR spec missing ${req}`);
    }
    if (fs.existsSync("/usr/bin/rpmspec")) {
      const parsedSpec = execFileSync("rpmspec", ["--parse", path.join(outChannels, "copr/zedpl.spec")], {
        encoding: "utf8",
      });
      assert.ok(parsedSpec.includes("/usr/bin/zedc-cross"), "rpmspec expanded COPR spec missing /usr/bin/zedc-cross");
      assert.ok(
        parsedSpec.includes("/usr/lib64/zed/backends") || parsedSpec.includes("/usr/lib/zed/backends"),
        "rpmspec expanded COPR spec missing libdir/zed/backends",
      );
    }

    // 4b. AUR & Omarchy PKGBUILD: bash -n AND live sandboxed package() execution!
    for (const rel of ["aur/PKGBUILD", "omarchy/PKGBUILD"]) {
      const pkgbuildPath = path.join(outChannels, rel);
      execFileSync("bash", ["-n", pkgbuildPath], { stdio: "pipe" });
      const pkgbuildTxt = await fsp.readFile(pkgbuildPath, "utf8");
      assert.ok(pkgbuildTxt.includes("zedc-cross"), `${rel} missing zedc-cross`);
      assert.ok(pkgbuildTxt.includes("/usr/lib/zed/backends"), `${rel} missing /usr/lib/zed/backends`);

      const fakeSrc = path.join(tmpDir, `src_${rel.replace("/", "_")}`);
      const fakePkg = path.join(tmpDir, `pkg_${rel.replace("/", "_")}`);
      const top = path.join(fakeSrc, "zedpl-v0.9.1-x86_64-linux");
      await fsp.mkdir(path.join(top, "bin"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/backends"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/libzed/src/core"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/libzed/zir/core"), { recursive: true });
      await fsp.writeFile(path.join(top, "bin/zedc"), "BIN_ZEDC", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "bin/zedc-cross"), "BIN_CROSS", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "bin/zedi"), "BIN_ZEDI", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "bin/zedsh"), "BIN_ZEDSH", { mode: 0o755 });
      await fsp.writeFile(path.join(top, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
      await fsp.writeFile(path.join(top, "lib/zed/rt/zed_start.o"), "START_OBJ");
      await fsp.writeFile(path.join(top, "lib/libzed/src/core/id.zed"), "pub fn id(x: i64) -> i64 { return x; }\n");
      await fsp.writeFile(path.join(top, "lib/libzed/zir/core/id.zir"), "ZIR1 core/id\n");
      await fsp.writeFile(path.join(top, "lib/libzed/libzed.so"), "ZMET\x00\x01SO", { mode: 0o755 });
      await fsp.writeFile(
        path.join(top, "lib/libzed/.zed_meta"),
        "schema_version=libzed.meta/v1\nprofile=full-3tier\ntier3_lib=libzed.so\nmtime_src_epoch=1767225480\nmtime_zir_epoch=1767225540\nmtime_lib_epoch=1767225600\nmtime_meta_epoch=1767225600\n",
      );
      await fsp.utimes(path.join(top, "lib/libzed/src/core/id.zed"), 1767225480, 1767225480);
      await fsp.utimes(path.join(top, "lib/libzed/zir/core/id.zir"), 1767225540, 1767225540);
      await fsp.utimes(path.join(top, "lib/libzed/libzed.so"), 1767225600, 1767225600);
      await fsp.utimes(path.join(top, "lib/libzed/.zed_meta"), 1767225600, 1767225600);
      for (const stem of CANONICAL_BACKEND_STEMS) {
        await fsp.writeFile(path.join(top, `lib/zed/backends/${stem}.so`), `PKG_${stem}`, { mode: 0o755 });
      }
      await fsp.writeFile(path.join(top, "LICENSE"), "MIT\n");

      const rPkg = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pkgbuildPath, fakeSrc, fakePkg,
      ]);
      assert.equal(rPkg.status, 0, `${rel} package() execution failed: ${rPkg.stderr}`);
      for (const [b, expected] of [
        ["zedc", "BIN_ZEDC"],
        ["zedc-cross", "BIN_CROSS"],
        ["zedi", "BIN_ZEDI"],
        ["zedsh", "BIN_ZEDSH"],
      ]) {
        const p = path.join(fakePkg, "usr/bin", b);
        const st = await fsp.lstat(p);
        assert.ok(st.isFile() && !st.isSymbolicLink(), `${rel} must install standalone regular file ${b}`);
        assert.equal(await fsp.readFile(p, "utf8"), expected);
      }
      for (const stem of CANONICAL_BACKEND_STEMS) {
        assert.equal(await fsp.readFile(path.join(fakePkg, `usr/lib/zed/backends/${stem}.so`), "utf8"), `PKG_${stem}`);
      }
      assert.equal(await fsp.readFile(path.join(fakePkg, "usr/lib/zed/rt/libzed_rt_pure.a"), "utf8"), "!<arch>\n");
      assert.equal(await fsp.readFile(path.join(fakePkg, "usr/lib/zed/rt/zed_start.o"), "utf8"), "START_OBJ");
      await assert.rejects(() => fsp.access(path.join(fakePkg, "usr/bin/lib")), `${rel} must NEVER create usr/bin/lib`);
    }

    // 4c. build_arch_packages.sh local build with 4 bins + pure-Zed RT + all 12 backends + --require-pure-rt --require-cross --require-backends
    const archBundle = path.join(tmpDir, "arch_bundle");
    await fsp.cp(outChannels, path.join(archBundle, "dist-channels"), { recursive: true });
    for (const arch of ["x86_64", "aarch64"]) {
      const base = path.join(archBundle, "extracted", `${arch}-linux`);
      await fsp.mkdir(path.join(base, "bin"), { recursive: true });
      await fsp.mkdir(path.join(base, "lib/zed/rt"), { recursive: true });
      await fsp.mkdir(path.join(base, "lib/zed/backends"), { recursive: true });
      await fsp.writeFile(path.join(base, "bin/zedc"), "ZEDC", { mode: 0o755 });
      await fsp.writeFile(path.join(base, "bin/zedc-cross"), "CROSS", { mode: 0o755 });
      await fsp.writeFile(path.join(base, "bin/zedi"), "ZEDI", { mode: 0o755 });
      await fsp.writeFile(path.join(base, "bin/zedsh"), "ZEDSH", { mode: 0o755 });
      await fsp.writeFile(path.join(base, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
      await fsp.writeFile(path.join(base, "lib/zed/rt/zed_start.o"), "START_OBJ");
      for (const stem of CANONICAL_BACKEND_STEMS) {
        await fsp.writeFile(path.join(base, `lib/zed/backends/${stem}.so`), `ARCH_${stem}`, { mode: 0o755 });
      }
    }
    const archOut = path.join(tmpDir, "arch_out");
    const rArch = await runCmd("bash", [
      path.join(repoRoot, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local",
      "--require-pure-rt",
      "--require-cross",
      "--require-backends",
      "--tag", "v0.9.1",
      "--bundle-dir", archBundle,
      "--out-dir", archOut,
      "--license", path.join(repoRoot, "LICENSE"),
    ]);
    assert.equal(rArch.status, 0, `build_arch_packages.sh v0.9.1 failed: ${rArch.stderr}`);
    for (const arch of ["x86_64", "aarch64"]) {
      const pkgFile = path.join(archOut, arch, `zedpl-bin-0.9.1-1-${arch}.pkg.tar.zst`);
      const list = execFileSync("tar", ["--zstd", "-tvf", pkgFile], { encoding: "utf8" });
      for (const bin of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
        assert.match(list, new RegExp(`^-rwxr-xr-x .*usr/bin/${bin}$`, "m"), `Arch ${arch} pkg missing standalone usr/bin/${bin}`);
      }
      assert.ok(!list.includes("usr/bin/zedi ->"), `Arch ${arch} pkg must not symlink zedi`);
      assert.ok(!list.includes("usr/bin/zedsh ->"), `Arch ${arch} pkg must not symlink zedsh`);
      for (const p of [
        "usr/lib/zed/rt/libzed_rt_pure.a",
        "usr/lib/zed/rt/zed_start.o",
        ...CANONICAL_BACKEND_STEMS.map((s) => `usr/lib/zed/backends/${s}.so`),
      ]) {
        assert.ok(list.includes(p), `Arch ${arch} pkg missing ${p}`);
      }
      assert.ok(!list.includes("usr/bin/lib"), `Arch ${arch} pkg must NEVER contain usr/bin/lib`);
      const pkginfo = execFileSync("tar", ["--zstd", "-xOf", pkgFile, ".PKGINFO"], { encoding: "utf8" });
      assert.ok(pkginfo.includes("provides = zedc-cross"), `Arch ${arch} .PKGINFO missing provides = zedc-cross`);
    }

    // 4d. Homebrew formula: ruby -c syntax check + 4 bins + #{lib}/zed/backends
    const brewPath = path.join(outChannels, "homebrew/Formula/zedpl.rb");
    if (fs.existsSync("/usr/bin/ruby")) {
      execFileSync("ruby", ["-c", brewPath], { stdio: "pipe" });
    }
    const brewTxt = await fsp.readFile(brewPath, "utf8");
    for (const tok of [
      'bin.install "bin/zedc"',
      'bin.install "bin/zedc-cross"',
      'bin.install "bin/zedi"',
      'bin.install "bin/zedsh"',
      '(lib/"zed/backends").install',
      '#{bin}/zedc-cross --version',
    ]) {
      assert.ok(brewTxt.includes(tok), `Homebrew formula missing ${tok}`);
    }

    // 4e. Scoop manifest: valid JSON + 4 bin shims + extract_dir preserving lib/zed/backends/
    const scoopJson = JSON.parse(await fsp.readFile(path.join(outChannels, "scoop/bucket/zedpl.json"), "utf8"));
    assert.deepEqual(
      scoopJson.bin,
      ["bin\\zedc.exe", "bin\\zedc-cross.exe", "bin\\zedi.exe", "bin\\zedsh.exe"],
      "Scoop manifest must expose bin shims for all 4 exes",
    );
    assert.equal(scoopJson.architecture["64bit"].extract_dir, "zedpl-v0.9.1-x86_64-windows");
    assert.equal(scoopJson.architecture.arm64.extract_dir, "zedpl-v0.9.1-aarch64-windows");
    assert.ok(String(scoopJson.notes || "").includes("lib\\zed\\backends"), "Scoop notes should document lib\\zed\\backends");

    // 4f. Chocolatey nuspec (valid XML) + chocolateyinstall.ps1
    const nuspecPath = path.join(outChannels, "chocolatey/zedpl.nuspec");
    const nuspecTxt = await fsp.readFile(nuspecPath, "utf8");
    {
      const stripped = nuspecTxt.replace(/<\?xml[\s\S]*?\?>/g, "").replace(/<!--[\s\S]*?-->/g, "");
      const stack = [];
      for (const m of stripped.matchAll(/<(\/?)([A-Za-z_][\w:.-]*)([^>]*)>/g)) {
        const [, closing, tag, attrs] = m;
        if (closing) {
          assert.equal(stack.pop(), tag, `XML mismatched closing tag </${tag}> in ${nuspecPath}`);
        } else if (!attrs.trim().endsWith("/")) {
          stack.push(tag);
        }
      }
      assert.equal(stack.length, 0, `XML unclosed tags [${stack.join(", ")}] in ${nuspecPath}`);
    }
    assert.ok(nuspecTxt.includes("zedc-cross") && nuspecTxt.includes("lib/zed/backends"), "Chocolatey nuspec missing zedc-cross/backends");
    const chocoPs1 = await fsp.readFile(path.join(outChannels, "chocolatey/tools/chocolateyinstall.ps1"), "utf8");
    assert.ok(chocoPs1.includes("zedc-cross.exe") && chocoPs1.includes("lib\\zed\\backends"), "Chocolatey install script missing zedc-cross.exe/backends");

    // 4g. nfpm.yaml: valid YAML, all 4 bins, pure-Zed rt, DEB -> /usr/lib/zed/backends/, RPM -> /usr/lib64/zed/backends/
    const nfpm = parseYamlViaPython(path.join(repoRoot, "packaging/nfpm.yaml"));
    const dsts = nfpm.contents.map((c) => c.dst);
    for (const d of [
      "/usr/bin/zedc",
      "/usr/bin/zedc-cross",
      "/usr/bin/zedi",
      "/usr/bin/zedsh",
      "/usr/lib/zed/rt/libzed_rt_pure.a",
      "/usr/lib/zed/rt/zed_start.o",
    ]) {
      assert.ok(dsts.includes(d), `nfpm.yaml missing dst ${d}`);
    }
    const debBe = nfpm.contents.find((c) => c.packager === "deb" && c.dst === "/usr/lib/zed/backends/");
    const rpmBe = nfpm.contents.find((c) => c.packager === "rpm" && c.dst === "/usr/lib64/zed/backends/");
    assert.ok(debBe && debBe.src.includes("lib/zed/backends/libzed_*"), "nfpm.yaml missing DEB /usr/lib/zed/backends/ entry");
    assert.ok(rpmBe && rpmBe.src.includes("lib/zed/backends/libzed_*"), "nfpm.yaml missing RPM /usr/lib64/zed/backends/ entry");

    // 4h. flake.nix: all 4 bins, pure-Zed rt, $out/lib/zed/backends, apps.zedc-cross, and version sync
    const flakeTxt = await fsp.readFile(path.join(repoRoot, "flake.nix"), "utf8");
    for (const tok of [
      "$out/bin/zedc",
      "$out/bin/zedc-cross",
      "$out/lib/zed/rt/libzed_rt_pure.a",
      "$out/lib/zed/rt/zed_start.o",
      "$out/lib/zed/backends",
      "zedc-cross = {",
    ]) {
      assert.ok(flakeTxt.includes(tok), `flake.nix missing ${tok}`);
    }
    execFileSync("bash", [path.join(repoRoot, "scripts/build_pure_zed_release.sh"), "check-version-sync"], {
      stdio: "pipe",
    });

    // 4i. Dockerfile: /usr/local/bin/{zedc,zedc-cross,zedi,zedsh} + pure-Zed rt + /usr/local/lib/zed/backends/
    const dockerTxt = await fsp.readFile(path.join(repoRoot, "packaging/Dockerfile"), "utf8");
    assert.ok(dockerTxt.includes("zedc-cross"), "Dockerfile missing zedc-cross");
    assert.ok(dockerTxt.includes("/usr/local/lib/zed/rt/libzed_rt_pure.a"), "Dockerfile missing /usr/local/lib/zed/rt/libzed_rt_pure.a");
    assert.ok(dockerTxt.includes("/usr/local/lib/zed/rt/zed_start.o"), "Dockerfile missing /usr/local/lib/zed/rt/zed_start.o");
    assert.ok(dockerTxt.includes("/usr/local/lib/zed/backends"), "Dockerfile missing /usr/local/lib/zed/backends");
    assert.ok(dockerTxt.includes("COPY dist/oci/${TARGETARCH}/lib/zed/ /usr/local/lib/zed/"), "Dockerfile must copy lib/zed/ tree (pure-Zed rt + backends)");

    // 4j. setup-zed/action.yml: valid YAML, all 4 bins, lib/zed/backends, verifies zedc & zedc-cross
    const actionYaml = parseYamlViaPython(path.join(repoRoot, "packaging/setup-zed/action.yml"));
    const unixStep = actionYaml.runs.steps.find((s) => s.shell === "bash");
    const winStep = actionYaml.runs.steps.find((s) => s.shell === "pwsh");
    assert.ok(unixStep && winStep, "setup-zed action must have both bash and pwsh steps");
    assert.ok(String(unixStep.env?.ZED_LIB_DIR || "").includes("lib/zed/backends"), "setup-zed action missing Linux ZED_LIB_DIR");
    assert.ok(String(winStep.env?.ZED_LIB_DIR || "").includes("lib\\zed\\backends"), "setup-zed action missing Windows ZED_LIB_DIR");
    assert.ok(unixStep.run.includes("zedc-cross") && unixStep.run.includes("zedc"), "setup-zed Unix step must verify zedc and zedc-cross");
    assert.ok(winStep.run.includes("zedc-cross.exe") && winStep.run.includes("zedc.exe"), "setup-zed Windows step must verify zedc.exe and zedc-cross.exe");

    console.log("PASS: 4. All rendered channel manifests, COPR, AUR/Omarchy, Homebrew, Scoop, Chocolatey, nfpm, flake.nix, Dockerfile, setup-zed");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

// ============================================================================
// 5. npm (@zedpl/cli + @zedpl/cli-*) & PyPI wheels (build_wheels + verify_wheels)
//    with ALL 4 binaries + orthogonal libzed_{be,os}_* backend dynlibs!
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "45n_npm_pypi_"));
  try {
    const extracted = path.join(tmpDir, "extracted");
    const platforms = [
      { dir: "x86_64-linux", ext: "", dylibExt: ".so", eMachine: 0x3e },
      { dir: "aarch64-linux", ext: "", dylibExt: ".so", eMachine: 0xb7 },
      { dir: "x86_64-macos", ext: "", dylibExt: ".dylib" },
      { dir: "aarch64-macos", ext: "", dylibExt: ".dylib" },
      { dir: "x86_64-windows", ext: ".exe", dylibExt: ".dll" },
      { dir: "aarch64-windows", ext: ".exe", dylibExt: ".dll" },
    ];
    for (const p of platforms) {
      const binDir = path.join(extracted, p.dir, "bin");
      const rtDir = path.join(extracted, p.dir, "lib/zed/rt");
      const beDir = path.join(extracted, p.dir, "lib/zed/backends");
      await fsp.mkdir(binDir, { recursive: true });
      await fsp.mkdir(rtDir, { recursive: true });
      await fsp.mkdir(beDir, { recursive: true });
      for (const name of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
        const body = p.ext ? "MZ_MOCK" : `#!/usr/bin/env sh\necho "${name} 0.9.1"\n`;
        await fsp.writeFile(path.join(binDir, `${name}${p.ext}`), body, { mode: 0o755 });
      }
      await fsp.writeFile(path.join(rtDir, "libzed_rt_pure.a"), "!<arch>\n");
      await fsp.writeFile(path.join(rtDir, "zed_start.o"), "START_OBJ");
      for (const stem of CANONICAL_BACKEND_STEMS) {
        await fsp.writeFile(path.join(beDir, `${stem}${p.dylibExt}`), `${stem}_${p.dir}`, { mode: 0o755 });
      }
    }

    // 5a. npm pack_and_smoke_test_npm.sh with --require-pure-rt --require-cross --require-backends
    const outNpm = path.join(tmpDir, "dist-npm");
    const outTgz = path.join(tmpDir, "dist-npm-tarballs");
    const rNpm = await runCmd("bash", [
      path.join(repoRoot, "packaging/npm/pack_and_smoke_test_npm.sh"),
      "v0.9.1",
      extracted,
      outNpm,
      outTgz,
      "--require-pure-rt",
      "--require-cross",
      "--require-backends",
    ]);
    assert.equal(rNpm.status, 0, `npm v0.9.1 pack+smoke failed: ${rNpm.stderr}`);
    assert.ok(rNpm.stdout.includes("zedc-cross 0.9.1"), `npm smoke test must run zedc-cross --version; got:\n${rNpm.stdout}`);

    const cliPkgJson = JSON.parse(await fsp.readFile(path.join(outNpm, "cli/package.json"), "utf8"));
    assert.deepEqual(Object.keys(cliPkgJson.bin).sort(), ["zedc", "zedc-cross", "zedi", "zedsh"]);

    // Verify fail-closed --require-backends when backend dir is missing
    const noBeRoot = path.join(tmpDir, "extracted_nobe");
    await fsp.cp(extracted, noBeRoot, { recursive: true });
    await fsp.rm(path.join(noBeRoot, "x86_64-linux/lib/zed/backends"), { recursive: true, force: true });
    const rNpmNoBe = await runCmd("node", [
      path.join(repoRoot, "packaging/npm/build_npm_packages.mjs"),
      "v0.9.1",
      noBeRoot,
      path.join(tmpDir, "dist-npm-nobe"),
      "--require-backends",
    ]);
    assert.notEqual(rNpmNoBe.status, 0, "build_npm_packages.mjs --require-backends must fail closed when backends missing");

    // 5b. PyPI build_wheels.mjs + verify_wheels.mjs with ELF stubs + --require-cross --require-backends
    const elfExtracted = path.join(tmpDir, "extracted_elf");
    for (const p of platforms) {
      const binDir = path.join(elfExtracted, p.dir, "bin");
      const rtDir = path.join(elfExtracted, p.dir, "lib/zed/rt");
      const beDir = path.join(elfExtracted, p.dir, "lib/zed/backends");
      await fsp.mkdir(binDir, { recursive: true });
      await fsp.mkdir(rtDir, { recursive: true });
      await fsp.mkdir(beDir, { recursive: true });
      for (const name of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
        const data = p.eMachine ? makeElfStub(p.eMachine, false) : Buffer.from(`BIN_${name}_${p.dir}`);
        await fsp.writeFile(path.join(binDir, `${name}${p.ext}`), data, { mode: 0o755 });
      }
      await fsp.writeFile(path.join(rtDir, "libzed_rt_pure.a"), Buffer.from("!<arch>\n"));
      await fsp.writeFile(path.join(rtDir, "zed_start.o"), p.eMachine ? makeElfStub(p.eMachine, false) : Buffer.from("START_OBJ"));
      for (const stem of CANONICAL_BACKEND_STEMS) {
        const beName = `${stem}${p.dylibExt}`;
        const data = p.eMachine ? makeElfStub(p.eMachine, true) : Buffer.from(`BE_${beName}_${p.dir}`);
        await fsp.writeFile(path.join(beDir, beName), data, { mode: 0o755 });
      }
    }

    const outPypi = path.join(tmpDir, "dist-pypi");
    const rWhl = await runCmd("node", [
      path.join(repoRoot, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1",
      elfExtracted,
      outPypi,
      "--require-pure-rt",
      "--require-cross",
      "--require-backends",
    ]);
    assert.equal(rWhl.status, 0, `build_wheels.mjs v0.9.1 failed: ${rWhl.stderr}`);

    // Verify wheel zip contents include scripts/zedc-cross, lib/zed/rt/{libzed_rt_pure.a,zed_start.o}, and data/lib/zed/backends/libzed_*
    const names = execFileSync(
      "unzip",
      ["-Z1", path.join(outPypi, "zedpl-0.9.1-py3-none-manylinux_2_34_x86_64.whl")],
      { encoding: "utf8" },
    )
      .split(/\r?\n/)
      .filter(Boolean);
    for (const req of [
      "zedpl-0.9.1.data/scripts/zedc",
      "zedpl-0.9.1.data/scripts/zedc-cross",
      "zedpl-0.9.1.data/scripts/zedi",
      "zedpl-0.9.1.data/scripts/zedsh",
      "zedpl-0.9.1.data/data/lib/zed/rt/libzed_rt_pure.a",
      "zedpl-0.9.1.data/data/lib/zed/rt/zed_start.o",
      ...CANONICAL_BACKEND_STEMS.map((s) => `zedpl-0.9.1.data/data/lib/zed/backends/${s}.so`),
    ]) {
      assert.ok(names.includes(req), `Linux wheel missing ${req}`);
    }

    // Mock readelf reporting GLIBC_2.34 -> verify_wheels.mjs --require-elf --require-pure-rt --require-cross --require-backends PASSES!
    const mockOkBin = path.join(tmpDir, "mock_readelf_ok");
    await fsp.mkdir(mockOkBin, { recursive: true });
    await fsp.writeFile(
      path.join(mockOkBin, "readelf"),
      [
        "#!/usr/bin/env sh",
        "cat <<EOF",
        "Version needs section '.gnu.version_r' contains 1 entry:",
        "  000000: Version: 1  File: libc.so.6  Cnt: 1",
        "  0x0010:   Name: GLIBC_2.34  Flags: none  Version: 2",
        "EOF",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );
    const rVerOk = await runCmd(
      "node",
      [
        path.join(repoRoot, "packaging/pypi/verify_wheels.mjs"),
        "v0.9.1",
        outPypi,
        "--require-elf",
        "--require-pure-rt",
        "--require-cross",
        "--require-backends",
      ],
      { env: { ...process.env, PATH: `${mockOkBin}:${process.env.PATH}` } },
    );
    assert.equal(rVerOk.status, 0, `verify_wheels.mjs v0.9.1 failed: ${rVerOk.stderr}`);

    // Mock readelf reporting GLIBC_2.39 ONLY on backend .so -> verify_wheels.mjs MUST FAIL CLOSED!
    const mockBadBeBin = path.join(tmpDir, "mock_readelf_bad_be");
    await fsp.mkdir(mockBadBeBin, { recursive: true });
    await fsp.writeFile(
      path.join(mockBadBeBin, "readelf"),
      [
        "#!/usr/bin/env sh",
        'case "$3" in',
        "  *libzed_*) ver=2.39 ;;",
        "  *) ver=2.34 ;;",
        "esac",
        "cat <<EOF",
        "Version needs section '.gnu.version_r' contains 1 entry:",
        "  000000: Version: 1  File: libc.so.6  Cnt: 1",
        '  0x0010:   Name: GLIBC_${ver}  Flags: none  Version: 2',
        "EOF",
        "",
      ].join("\n"),
      { mode: 0o755 },
    );
    const rVerBadBe = await runCmd(
      "node",
      [
        path.join(repoRoot, "packaging/pypi/verify_wheels.mjs"),
        "v0.9.1",
        outPypi,
        "--require-elf",
        "--require-cross",
        "--require-backends",
      ],
      { env: { ...process.env, PATH: `${mockBadBeBin}:${process.env.PATH}` } },
    );
    assert.notEqual(rVerBadBe.status, 0, "verify_wheels.mjs must fail closed when backend .so exceeds GLIBC 2.34");
    assert.ok(rVerBadBe.stderr.includes("GLIBC_2.39"), `expected GLIBC_2.39 diagnostic, got: ${rVerBadBe.stderr}`);

    console.log("PASS: 5. npm & PyPI wheels package & verify all 4 binaries + orthogonal backend dynlibs");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
}

console.log("ALL_TWO_BINARY_INSTALLERS_V091_TESTS_PASSED");
