#!/usr/bin/env node
// RED->GREEN end-to-end regression suite for 3-tier libzed packaging across
// release staging (build_pure_zed_release.sh, .github/workflows/release.yml)
// and ALL 16 distribution channels (pi80c).
//
// Zero-Python: uses only Node.js built-ins + POSIX shell tools.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import crypto from "node:crypto";
import fs from "node:fs";
import fsp from "node:fs/promises";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../..");
const BUILD_SH = path.join(REPO_ROOT, "scripts/build_pure_zed_release.sh");
const PKG_LIBZED_SH = path.join(REPO_ROOT, "scripts/package_libzed_3tier.sh");
const INSTALL_SH = path.join(REPO_ROOT, "packaging/install.sh");
const SITE_INSTALL_SH = path.join(REPO_ROOT, "docs/site/install.sh");
const INSTALL_PS1 = path.join(REPO_ROOT, "packaging/install.ps1");
const SITE_INSTALL_PS1 = path.join(REPO_ROOT, "docs/site/install.ps1");

const CANONICAL_12_STEMS = [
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

const FOUR_BINS = ["zedc", "zedc-cross", "zedi", "zedsh"];
const NATIVE_PLATFORMS = [
  { dir: "x86_64-linux", ext: "", dylibExt: ".so" },
  { dir: "aarch64-linux", ext: "", dylibExt: ".so" },
  { dir: "x86_64-macos", ext: "", dylibExt: ".dylib" },
  { dir: "aarch64-macos", ext: "", dylibExt: ".dylib" },
  { dir: "x86_64-windows", ext: ".exe", dylibExt: ".dll" },
  { dir: "aarch64-windows", ext: ".exe", dylibExt: ".dll" },
];

const SDE = 1767300000; // Custom deterministic SOURCE_DATE_EPOCH (T2=SDE, T1=SDE-60, T0=SDE-120)
const T2 = SDE;
const T1 = SDE - 60;
const T0 = SDE - 120;

const MISE_INSTALL_SH = path.join(REPO_ROOT, "packaging/mise-asdf/bin/install");

function scrubbedEnv(overrides = {}) {
  const env = { ...process.env };
  delete env.ZED_LIBZED_DIR;
  delete env.ZED_INSTALL_DIR;
  delete env.ZED_LIB_DIR;
  for (const [k, v] of Object.entries(overrides)) {
    if (v === undefined) delete env[k];
    else env[k] = v;
  }
  return env;
}

function runCmd(cmd, args, opts = {}) {
  const rawEnv = opts.env ? { ...opts.env } : scrubbedEnv();
  if (
    process.env.ZED_LIBZED_DIR !== undefined &&
    rawEnv.ZED_LIBZED_DIR === process.env.ZED_LIBZED_DIR &&
    !opts.allowInheritedLibzedDir
  ) {
    delete rawEnv.ZED_LIBZED_DIR;
  }
  const spawnOpts = { ...opts, env: rawEnv };
  delete spawnOpts.allowInheritedLibzedDir;
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, {
      stdio: ["ignore", "pipe", "pipe"],
      ...spawnOpts,
    });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => { stdout += d.toString("utf8"); });
    child.stderr.on("data", (d) => { stderr += d.toString("utf8"); });
    child.on("error", reject);
    child.on("close", (code, signal) => resolve({ status: code, signal, stdout, stderr }));
  });
}

function sha256File(filePath) {
  return crypto.createHash("sha256").update(fs.readFileSync(filePath)).digest("hex");
}

function hostTarget() {
  const osTag = process.platform === "darwin" ? "macos" : "linux";
  const dylibExt = osTag === "macos" ? ".dylib" : ".so";
  const archTag = process.arch === "arm64" ? "aarch64" : "x86_64";
  return { osTag, archTag, dylibExt, target: `${archTag}-${osTag}` };
}

async function createSampleLibzedSrc(rootDir) {
  const srcDir = path.join(rootDir, "sample_libzed_src");
  await fsp.mkdir(path.join(srcDir, "core"), { recursive: true });
  await fsp.mkdir(path.join(srcDir, "math"), { recursive: true });
  await fsp.writeFile(
    path.join(srcDir, "core/identity.zed"),
    "PortCaps = [];\n\n/// Returns the input value unchanged.\nidentity(x: int) -> int = x;\n",
  );
  await fsp.writeFile(
    path.join(srcDir, "math/add.zed"),
    "PortCaps = [];\n\n/// Adds two 64-bit signed integers.\nadd(a: int, b: int) -> int = a + b;\n",
  );
  return srcDir;
}

async function stageLibzedViaReleaseScript(stageRoot, target, sampleSrcDir, sde = SDE) {
  const zirBin = process.env.ZED_EMIT_ZIR_BIN || process.env.ZED_STAGE2_COMPILER || process.env.ZEDC || process.env.ZED_COMPILER || "/tmp/stage2_latest";
  const res = await runCmd("bash", [
    BUILD_SH,
    "stage-libzed-3tier",
    "--target", target,
    "--tag", "v0.9.1",
    "--stage-dir", stageRoot,
    "--libzed-src-dir", sampleSrcDir,
  ], {
    env: scrubbedEnv({ SOURCE_DATE_EPOCH: String(sde), ZED_EMIT_ZIR_BIN: zirBin }),
  });
  assert.equal(res.status, 0, `stage-libzed-3tier failed for ${target}: ${res.stderr}`);
}

async function populateFullNativeTree(rootDir, sampleSrcDir, sde = SDE) {
  for (const p of NATIVE_PLATFORMS) {
    const platDir = path.join(rootDir, p.dir);
    await fsp.mkdir(path.join(platDir, "bin"), { recursive: true });
    await fsp.mkdir(path.join(platDir, "lib/zed/rt"), { recursive: true });
    await fsp.mkdir(path.join(platDir, "lib/zed/backends"), { recursive: true });
    for (const bin of FOUR_BINS) {
      const content = p.ext
        ? `MZ_MOCK_${bin}_0.9.1`
        : `#!/usr/bin/env sh\necho "${bin} 0.9.1 (pi80c-rtg)"\n`;
      await fsp.writeFile(path.join(platDir, "bin", `${bin}${p.ext}`), content, { mode: 0o755 });
    }
    await fsp.writeFile(path.join(platDir, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\nMOCK_PURE_RT");
    await fsp.writeFile(path.join(platDir, "lib/zed/rt/zed_start.o"), "MOCK_START_OBJ");
    for (const stem of CANONICAL_12_STEMS) {
      await fsp.writeFile(
        path.join(platDir, "lib/zed/backends", `${stem}${p.dylibExt}`),
        `ZABI1_${stem}_${p.dir}`,
        { mode: 0o755 },
      );
    }
    await stageLibzedViaReleaseScript(platDir, p.dir, sampleSrcDir, sde);
  }
}

async function renderManifestsTo(tmpDir) {
  const outDir = path.join(tmpDir, "rendered_manifests");
  const sumsFile = path.join(tmpDir, "SHA256SUMS.txt");
  const h = "a".repeat(64);
  const lines = [
    `${h}  zedpl-v0.9.1-x86_64-linux.tar.xz`,
    `${h}  zedpl-v0.9.1-aarch64-linux.tar.xz`,
    `${h}  zedpl-v0.9.1-x86_64-macos.tar.xz`,
    `${h}  zedpl-v0.9.1-aarch64-macos.tar.xz`,
    `${h}  zedpl-v0.9.1-x86_64-windows.zip`,
    `${h}  zedpl-v0.9.1-aarch64-windows.zip`,
    `${h}  zedpl-v0.9.1-riscv64-linux.tar.xz`,
    `${h}  zedpl-v0.9.1-wasm32-wasi.tar.xz`,
  ];
  await fsp.writeFile(sumsFile, lines.join("\n") + "\n", "utf8");
  const r = await runCmd("node", [
    path.join(REPO_ROOT, "packaging/render_channel_manifests.mjs"),
    "0.9.1",
    sumsFile,
    outDir,
  ]);
  assert.equal(r.status, 0, `render_channel_manifests.mjs failed: ${r.stderr}`);
  return outDir;
}

function readLibzedEpochs(libzedDir, libName) {
  const walk = (dir, ext) => {
    const out = [];
    for (const name of fs.readdirSync(dir)) {
      const full = path.join(dir, name);
      const st = fs.lstatSync(full);
      if (st.isDirectory()) out.push(...walk(full, ext));
      else if (st.isFile() && name.endsWith(ext)) out.push(Math.floor(st.mtimeMs / 1000));
    }
    return out;
  };
  const srcEpochs = walk(path.join(libzedDir, "src"), ".zed");
  const zirEpochs = walk(path.join(libzedDir, "zir"), ".zir");
  const libEpoch = Math.floor(fs.statSync(path.join(libzedDir, libName)).mtimeMs / 1000);
  const metaEpoch = Math.floor(fs.statSync(path.join(libzedDir, ".zed_meta")).mtimeMs / 1000);
  return {
    maxSrc: Math.max(...srcEpochs),
    minZir: Math.min(...zirEpochs),
    maxZir: Math.max(...zirEpochs),
    libEpoch,
    metaEpoch,
  };
}

function assertMonotonicEpochs(epochs, maxAllowed, label) {
  assert.ok(epochs.maxSrc < epochs.minZir, `${label}: expected maxSrc(${epochs.maxSrc}) < minZir(${epochs.minZir})`);
  assert.ok(epochs.minZir <= epochs.maxZir, `${label}: expected minZir(${epochs.minZir}) <= maxZir(${epochs.maxZir})`);
  assert.ok(epochs.maxZir < epochs.libEpoch, `${label}: expected maxZir(${epochs.maxZir}) < lib(${epochs.libEpoch})`);
  assert.ok(epochs.maxZir < epochs.metaEpoch, `${label}: expected maxZir(${epochs.maxZir}) < meta(${epochs.metaEpoch})`);
  if (maxAllowed !== undefined) {
    assert.ok(epochs.libEpoch <= maxAllowed, `${label}: libEpoch(${epochs.libEpoch}) > SDE(${maxAllowed})`);
    assert.ok(epochs.metaEpoch <= maxAllowed, `${label}: metaEpoch(${epochs.metaEpoch}) > SDE(${maxAllowed})`);
  }
}

// ============================================================================
// 1. Release Staging + Archive Round-Trip (.tar.xz & .zip + pure-Node ZIP)
// ============================================================================
test("1. Release staging (stage-libzed-3tier) + tar.xz/zip round-trip preserve T0 < T1 < T2 <= SOURCE_DATE_EPOCH", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pi80c-stage-"));
  try {
    const sampleSrc = await createSampleLibzedSrc(tmpDir);

    // Stage all 8 targets (6 native + riscv64-linux + wasm32-wasi) with SOURCE_DATE_EPOCH
    const targets = [
      { id: "x86_64-linux", lib: "libzed.so", magic: Buffer.from([0x7f, 0x45, 0x4c, 0x46]) },
      { id: "aarch64-linux", lib: "libzed.so", magic: Buffer.from([0x7f, 0x45, 0x4c, 0x46]) },
      { id: "riscv64-linux", lib: "libzed.so", magic: Buffer.from([0x7f, 0x45, 0x4c, 0x46]) },
      { id: "x86_64-macos", lib: "libzed.dylib", magic: Buffer.from([0xcf, 0xfa, 0xed, 0xfe]) },
      { id: "aarch64-macos", lib: "libzed.dylib", magic: Buffer.from([0xcf, 0xfa, 0xed, 0xfe]) },
      { id: "x86_64-windows", lib: "libzed.dll", magic: Buffer.from("MZ") },
      { id: "aarch64-windows", lib: "libzed.dll", magic: Buffer.from("MZ") },
      { id: "wasm32-wasi", lib: "libzed.wasm", magic: Buffer.from([0x00, 0x61, 0x73, 0x6d]) },
    ];
    for (const t of targets) {
      const stageRoot = path.join(tmpDir, "stage", `zedpl-v0.9.1-${t.id}`);
      await fsp.mkdir(path.join(stageRoot, "bin"), { recursive: true });
      await stageLibzedViaReleaseScript(stageRoot, t.id, sampleSrc, SDE);

      const lzDir = path.join(stageRoot, "lib/libzed");
      const libBuf = await fsp.readFile(path.join(lzDir, t.lib));
      assert.ok(
        libBuf.subarray(0, t.magic.length).equals(t.magic),
        `${t.id}: ${t.lib} magic mismatch`,
      );
      assert.ok(libBuf.includes(Buffer.from("ZMET\x00\x01")), `${t.id}: ${t.lib} missing embedded ZMET\\x00\\x01`);

      const epochs = readLibzedEpochs(lzDir, t.lib);
      assert.equal(epochs.maxSrc, T0, `${t.id}: src mtime must equal SDE-120`);
      assert.equal(epochs.minZir, T1, `${t.id}: zir mtime must equal SDE-60`);
      assert.equal(epochs.libEpoch, T2, `${t.id}: lib mtime must equal SDE`);
      assert.equal(epochs.metaEpoch, T2, `${t.id}: meta mtime must equal SDE`);

      const v = await runCmd("sh", [
        PKG_LIBZED_SH, "verify",
        "--libzed-dir", lzDir,
        "--stage-root", stageRoot,
        "--require-embedded-meta",
        "--min-fns", "1",
        "--min-types", "0",
        "--max-epoch", String(SDE),
      ]);
      assert.equal(v.status, 0, `${t.id}: package_libzed_3tier.sh verify failed: ${v.stderr}`);
    }

    // Round-trip .tar.xz (no global --mtime flattening!)
    const tarPath = path.join(tmpDir, "zedpl-v0.9.1-x86_64-linux.tar.xz");
    execFileSync("tar", ["-C", path.join(tmpDir, "stage"), "-cJf", tarPath, "zedpl-v0.9.1-x86_64-linux"]);
    const tarExt = path.join(tmpDir, "tar_extract");
    await fsp.mkdir(tarExt, { recursive: true });
    execFileSync("tar", ["-C", tarExt, "-xJf", tarPath]);
    const tarEpochs = readLibzedEpochs(path.join(tarExt, "zedpl-v0.9.1-x86_64-linux/lib/libzed"), "libzed.so");
    assertMonotonicEpochs(tarEpochs, SDE, "tar.xz round-trip");
    assert.equal(tarEpochs.maxSrc, T0);
    assert.equal(tarEpochs.minZir, T1);
    assert.equal(tarEpochs.libEpoch, T2);

    // Round-trip Windows .zip via build_pure_zed_release.sh pure-Node ZIP fallback (hide `zip` from PATH!)
    const winStage = path.join(tmpDir, "stage/zedpl-v0.9.1-x86_64-windows");
    for (const exe of ["zedc.exe", "zedc-cross.exe", "zedi.exe", "zedsh.exe"]) {
      await fsp.writeFile(path.join(winStage, "bin", exe), `MZ_MOCK_${exe}`);
    }
    await fsp.mkdir(path.join(winStage, "lib/zed/rt"), { recursive: true });
    await fsp.mkdir(path.join(winStage, "lib/zed/backends"), { recursive: true });
    await fsp.writeFile(path.join(winStage, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\nMOCK_PURE_RT");
    await fsp.writeFile(path.join(winStage, "lib/zed/rt/zed_start.o"), "MOCK_START_OBJ");
    for (const stem of CANONICAL_12_STEMS) {
      await fsp.writeFile(path.join(winStage, `lib/zed/backends/${stem}.dll`), `ZABI1_${stem}`);
    }
    const zipOut = path.join(tmpDir, "out_zip");
    await fsp.mkdir(zipOut, { recursive: true });
    const noZipBin = path.join(tmpDir, "no_zip_bin");
    await fsp.mkdir(noZipBin, { recursive: true });
    // Symlink essential commands EXCEPT zip so package_release_archive takes the pure-Node ZIP writer path
    for (const cmd of ["bash", "sh", "node", "tar", "xz", "sha256sum", "awk", "sed", "grep", "find", "sort", "stat", "touch", "cp", "mv", "rm", "mkdir", "chmod", "cat", "head", "tail", "tr", "cut", "dirname", "basename", "mktemp", "env", "date", "wc", "ls"]) {
      try {
        const resolved = execFileSync("which", [cmd], { encoding: "utf8" }).trim();
        if (resolved) await fsp.symlink(resolved, path.join(noZipBin, cmd));
      } catch (_) {}
    }
    const rZip = await runCmd("bash", [
      BUILD_SH,
      "package-archive",
      "--target", "x86_64-windows",
      "--tag", "v0.9.1",
      "--stage-dir", winStage,
      "--out-dir", zipOut,
    ], {
      env: scrubbedEnv({ PATH: noZipBin, SOURCE_DATE_EPOCH: String(SDE) }),
    });
    assert.equal(rZip.status, 0, `pure-Node ZIP fallback failed: ${rZip.stderr}`);
    const zipFile = path.join(zipOut, "zedpl-v0.9.1-x86_64-windows.zip");
    assert.ok(fs.existsSync(zipFile), "pure-Node ZIP archive not created");
    const zipExt = path.join(tmpDir, "zip_extract");
    await fsp.mkdir(zipExt, { recursive: true });
    execFileSync("unzip", ["-q", zipFile, "-d", zipExt], { env: scrubbedEnv({ TZ: "UTC" }) });
    const zipEpochs = readLibzedEpochs(path.join(zipExt, "zedpl-v0.9.1-x86_64-windows/lib/libzed"), "libzed.dll");
    assertMonotonicEpochs(zipEpochs, SDE, "pure-Node ZIP round-trip");
    assert.equal(zipEpochs.maxSrc, T0, "pure-Node ZIP must preserve T0 on src/*.zed");
    assert.equal(zipEpochs.minZir, T1, "pure-Node ZIP must preserve T1 on zir/*.zir");
    assert.equal(zipEpochs.libEpoch, T2, "pure-Node ZIP must preserve T2 on libzed.dll");
    assert.equal(zipEpochs.metaEpoch, T2, "pure-Node ZIP must preserve T2 on .zed_meta");

    // Verify release.yml wiring tokens
    const relYml = await fsp.readFile(path.join(REPO_ROOT, ".github/workflows/release.yml"), "utf8");
    for (const tok of [
      "SOURCE_DATE_EPOCH:",
      "--require-libzed",
      "scripts/package_libzed_3tier.sh verify",
      "scripts/package_libzed_3tier.sh stamp",
      "lib/libzed",
      ".zed_meta",
      "libzed.dll",
    ]) {
      assert.ok(relYml.includes(tok), `release.yml missing required 3-tier libzed token: ${tok}`);
    }
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

// ============================================================================
// 2. Universal Installers (install.sh, install.ps1), mise/asdf, setup-zed
// ============================================================================
test("2. install.sh, install.ps1, mise-asdf, and setup-zed install 3-tier libzed in sibling lib/libzed and fail closed", async () => {
  assert.ok(
    (await fsp.readFile(INSTALL_SH)).equals(await fsp.readFile(SITE_INSTALL_SH)),
    "packaging/install.sh and docs/site/install.sh must be byte-identical",
  );
  assert.ok(
    (await fsp.readFile(INSTALL_PS1)).equals(await fsp.readFile(SITE_INSTALL_PS1)),
    "packaging/install.ps1 and docs/site/install.ps1 must be byte-identical",
  );

  // Check PowerShell check_ps1_bin_lib_layout invariant on install.ps1
  const ps1Text = await fsp.readFile(INSTALL_PS1, "utf8");
  for (const [idx, line] of ps1Text.split(/\r?\n/).entries()) {
    if (line.includes("bin\\lib") || line.includes("bin/lib")) {
      const trimmed = line.trimStart();
      assert.ok(
        trimmed.startsWith("#") || trimmed.startsWith("throw ") || trimmed.startsWith("if ") || trimmed.startsWith("if("),
        `install.ps1 line ${idx + 1} violates check_ps1_bin_lib_layout: ${line}`,
      );
    }
  }
  for (const tok of [
    "Copy-TreePreserveUtc",
    "Test-Libzed3TierTree",
    "Assert-NotLibzedSourceCheckout",
    "lib\\libzed",
    "SetLastWriteTimeUtc",
    "ZED_REQUIRE_LIBZED",
    "zed.manifest",
    "error: refusing to overwrite libzed source checkout at",
  ]) {
    assert.ok(ps1Text.includes(tok), `install.ps1 missing required 3-tier libzed / source-checkout guard token: ${tok}`);
  }
  assert.ok(ps1Text.includes('".git"'), "install.ps1 source-checkout guard must check for .git");

  const miseText = await fsp.readFile(MISE_INSTALL_SH, "utf8");
  for (const tok of [
    "/.git",
    "/zed.manifest",
    "error: refusing to overwrite libzed source checkout at",
    "unset ZED_LIBZED_DIR",
  ]) {
    assert.ok(miseText.includes(tok), `mise-asdf/bin/install missing source-checkout guard token: ${tok}`);
  }

  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pi80c-inst-"));
  const { target, dylibExt } = hostTarget();
  const libName = `libzed${dylibExt}`;
  let server;
  try {
    const sampleSrc = await createSampleLibzedSrc(tmpDir);
    const srvDir = path.join(tmpDir, "srv");
    await fsp.mkdir(path.join(srvDir, "good"), { recursive: true });
    await fsp.mkdir(path.join(srvDir, "inverted"), { recursive: true });
    await fsp.mkdir(path.join(srvDir, "nolibzed"), { recursive: true });
    await fsp.mkdir(path.join(srvDir, "symlink"), { recursive: true });
    await fsp.copyFile(INSTALL_SH, path.join(srvDir, "install.sh"));

    const archiveName = `zedpl-v0.9.1-${target}.tar.xz`;
    const buildTarball = async (variant, mutateFn) => {
      const work = path.join(tmpDir, `build_${variant}`);
      const top = path.join(work, `zedpl-v0.9.1-${target}`);
      await fsp.mkdir(path.join(top, "bin"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/backends"), { recursive: true });
      for (const b of FOUR_BINS) {
        await fsp.writeFile(path.join(top, "bin", b), `#!/usr/bin/env sh\necho "${b} 0.9.1"\n`, { mode: 0o755 });
      }
      await fsp.writeFile(path.join(top, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\nMOCK");
      await fsp.writeFile(path.join(top, "lib/zed/rt/zed_start.o"), "MOCK_OBJ");
      for (const stem of CANONICAL_12_STEMS) {
        await fsp.writeFile(path.join(top, `lib/zed/backends/${stem}${dylibExt}`), "BE", { mode: 0o755 });
      }
      if (variant !== "nolibzed") {
        await stageLibzedViaReleaseScript(top, target, sampleSrc, SDE);
      }
      if (mutateFn) await mutateFn(top);
      const outTar = path.join(srvDir, variant, archiveName);
      execFileSync("tar", ["-C", work, "-cJf", outTar, `zedpl-v0.9.1-${target}`]);
      const sha = sha256File(outTar);
      await fsp.writeFile(path.join(srvDir, variant, "SHA256SUMS.txt"), `${sha}  ${archiveName}\n`, "utf8");
    };

    await buildTarball("good", null);
    await buildTarball("inverted", async (top) => {
      // Invert mtimes so src > zir!
      await fsp.utimes(path.join(top, "lib/libzed/src/core/identity.zed"), T2 + 60, T2 + 60);
    });
    await buildTarball("nolibzed", null);
    await buildTarball("symlink", async (top) => {
      await fsp.symlink("identity.zed", path.join(top, "lib/libzed/src/core/link.zed"));
    });

    server = http.createServer((req, res) => {
      const rel = decodeURIComponent((req.url || "/").replace(/^\/+/, ""));
      const full = path.join(srvDir, rel);
      if (!full.startsWith(srvDir) || !fs.existsSync(full) || fs.statSync(full).isDirectory()) {
        res.writeHead(404);
        res.end("not found");
        return;
      }
      res.writeHead(200);
      fs.createReadStream(full).pipe(res);
    });
    await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
    const port = server.address().port;
    const baseUrl = `http://127.0.0.1:${port}`;

    // 2a. Default ~/.local/bin -> installs 3-tier libzed in ~/.local/lib/libzed preserving T0 < T1 < T2
    const fakeHome = path.join(tmpDir, "home");
    const rDefault = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: fakeHome,
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_REQUIRE_CROSS: "1",
        ZED_REQUIRE_BACKENDS: "1",
        ZED_REQUIRE_LIBZED: "1",
      }),
    });
    assert.equal(rDefault.status, 0, `install.sh default install failed: ${rDefault.stderr}`);
    const installedLz = path.join(fakeHome, ".local/lib/libzed");
    assert.ok(!fs.existsSync(path.join(fakeHome, ".local/bin/lib")), "install.sh must NEVER create .local/bin/lib");
    assertMonotonicEpochs(readLibzedEpochs(installedLz, libName), SDE, "install.sh default");

    // 2b. Negative control: inverted mtime archive fails closed AND leaves existing good installation UNTOUCHED!
    const rInv = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: fakeHome,
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/inverted`,
        ZED_REQUIRE_LIBZED: "1",
      }),
    });
    assert.notEqual(rInv.status, 0, "install.sh must fail closed on inverted libzed mtimes");
    assert.match(rInv.stderr, /monotonic mtime/i);
    assertMonotonicEpochs(readLibzedEpochs(installedLz, libName), SDE, "existing install preserved after rejection");

    // 2c. Negative control: ZED_LIBZED_DIR inside bin/lib fails closed
    const rBadDir = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: fakeHome,
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_LIBZED_DIR: path.join(fakeHome, ".local/bin/lib/libzed"),
      }),
    });
    assert.notEqual(rBadDir.status, 0, "install.sh must reject forbidden bin/lib ZED_LIBZED_DIR");

    // 2d. Negative control: missing lib/libzed fails under ZED_REQUIRE_LIBZED=1
    const rNoLz = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: path.join(tmpDir, "home_nolz"),
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/nolibzed`,
        ZED_REQUIRE_LIBZED: "1",
      }),
    });
    assert.notEqual(rNoLz.status, 0, "install.sh must fail closed when lib/libzed missing under ZED_REQUIRE_LIBZED=1");

    // 2e. Negative control: symlink inside lib/libzed fails closed
    const rSym = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: path.join(tmpDir, "home_sym"),
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/symlink`,
        ZED_REQUIRE_LIBZED: "1",
      }),
    });
    assert.notEqual(rSym.status, 0, "install.sh must fail closed on symlink inside lib/libzed");

    // 2f. mise-asdf/bin/install installs 3-tier libzed to $ASDF_INSTALL_PATH/lib/libzed & rejects bin/lib
    const misePath = path.join(tmpDir, "mise_ok");
    const rMise = await runCmd(MISE_INSTALL_SH, [], {
      env: scrubbedEnv({
        ASDF_INSTALL_VERSION: "0.9.1",
        ASDF_INSTALL_PATH: misePath,
        ZED_INSTALLER_URL: `${baseUrl}/install.sh`,
        ZED_INSTALLER_SHA256: sha256File(INSTALL_SH),
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_REQUIRE_CROSS: "1",
        ZED_REQUIRE_BACKENDS: "1",
        ZED_REQUIRE_LIBZED: "1",
      }),
    });
    assert.equal(rMise.status, 0, `mise-asdf install failed: ${rMise.stderr}`);
    assertMonotonicEpochs(readLibzedEpochs(path.join(misePath, "lib/libzed"), libName), SDE, "mise-asdf");
    const rMiseBad = await runCmd(MISE_INSTALL_SH, [], {
      env: scrubbedEnv({
        ASDF_INSTALL_VERSION: "0.9.1",
        ASDF_INSTALL_PATH: path.join(tmpDir, "mise_bad"),
        ZED_INSTALLER_URL: `${baseUrl}/install.sh`,
        ZED_INSTALLER_SHA256: sha256File(INSTALL_SH),
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_LIBZED_DIR: path.join(tmpDir, "mise_bad/bin/lib/libzed"),
      }),
    });
    assert.notEqual(rMiseBad.status, 0, "mise-asdf must reject forbidden bin/lib ZED_LIBZED_DIR");

    // 2g. setup-zed/action.yml checks
    const actionTxt = await fsp.readFile(path.join(REPO_ROOT, "packaging/setup-zed/action.yml"), "utf8");
    assert.ok(actionTxt.includes("ZED_LIBZED_DIR"), "setup-zed/action.yml must configure ZED_LIBZED_DIR");
    assert.ok(actionTxt.includes("require-libzed"), "setup-zed/action.yml must expose require-libzed input");
    assert.ok(!actionTxt.includes("bin/lib") && !actionTxt.includes("bin\\lib"), "setup-zed must never reference bin/lib");

    // 2h. RTG negative control: install.sh MUST refuse fail-closed when ZED_LIBZED_DIR points to a
    //     source checkout containing .git (dir) + zed.manifest and leave every file 100% untouched!
    const checkoutBoth = path.join(tmpDir, "fake_libzed_checkout_both");
    await fsp.mkdir(path.join(checkoutBoth, ".git"), { recursive: true });
    await fsp.writeFile(path.join(checkoutBoth, ".git/HEAD"), "ref: refs/heads/main\n", "utf8");
    await fsp.writeFile(path.join(checkoutBoth, "zed.manifest"), 'name = "libzed"\n', "utf8");
    await fsp.writeFile(path.join(checkoutBoth, "SENTINEL.txt"), "DO_NOT_OVERWRITE_BOTH\n", "utf8");
    const rCheckoutBoth = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: path.join(tmpDir, "home_checkout_both"),
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_LIBZED_DIR: checkoutBoth,
        ZED_NO_MODIFY_PATH: "1",
      }),
    });
    assert.notEqual(rCheckoutBoth.status, 0, "install.sh must fail closed when ZED_LIBZED_DIR contains .git and zed.manifest");
    assert.match(
      rCheckoutBoth.stderr,
      /error: refusing to overwrite libzed source checkout at .* \(contains \.git or zed\.manifest\); unset ZED_LIBZED_DIR or choose an install directory/,
    );
    assert.equal(await fsp.readFile(path.join(checkoutBoth, "SENTINEL.txt"), "utf8"), "DO_NOT_OVERWRITE_BOTH\n");
    assert.equal(await fsp.readFile(path.join(checkoutBoth, ".git/HEAD"), "utf8"), "ref: refs/heads/main\n");
    assert.equal(await fsp.readFile(path.join(checkoutBoth, "zed.manifest"), "utf8"), 'name = "libzed"\n');
    assert.ok(!fs.existsSync(path.join(checkoutBoth, ".zed_meta")), "install.sh must not write .zed_meta into source checkout");

    // 2i. RTG negative control: .git as a regular file (worktree/submodule) alone fails closed!
    const checkoutGitFile = path.join(tmpDir, "fake_libzed_checkout_gitfile");
    await fsp.mkdir(checkoutGitFile, { recursive: true });
    await fsp.writeFile(path.join(checkoutGitFile, ".git"), "gitdir: /fake/worktree\n", "utf8");
    await fsp.writeFile(path.join(checkoutGitFile, "SENTINEL.txt"), "DO_NOT_OVERWRITE_GITFILE\n", "utf8");
    const rCheckoutGitFile = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: path.join(tmpDir, "home_checkout_gitfile"),
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_LIBZED_DIR: checkoutGitFile,
        ZED_NO_MODIFY_PATH: "1",
      }),
    });
    assert.notEqual(rCheckoutGitFile.status, 0, "install.sh must fail closed when ZED_LIBZED_DIR contains a .git file");
    assert.match(rCheckoutGitFile.stderr, /error: refusing to overwrite libzed source checkout at/);
    assert.equal(await fsp.readFile(path.join(checkoutGitFile, ".git"), "utf8"), "gitdir: /fake/worktree\n");
    assert.equal(await fsp.readFile(path.join(checkoutGitFile, "SENTINEL.txt"), "utf8"), "DO_NOT_OVERWRITE_GITFILE\n");

    // 2j. RTG negative control: zed.manifest alone (without .git) fails closed!
    const checkoutManifestOnly = path.join(tmpDir, "fake_libzed_checkout_manifest");
    await fsp.mkdir(checkoutManifestOnly, { recursive: true });
    await fsp.writeFile(path.join(checkoutManifestOnly, "zed.manifest"), 'name = "libzed"\n', "utf8");
    await fsp.writeFile(path.join(checkoutManifestOnly, "SENTINEL.txt"), "DO_NOT_OVERWRITE_MANIFEST\n", "utf8");
    const rCheckoutManifest = await runCmd("sh", [INSTALL_SH], {
      env: scrubbedEnv({
        HOME: path.join(tmpDir, "home_checkout_manifest"),
        ZED_VERSION: "v0.9.1",
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_LIBZED_DIR: checkoutManifestOnly,
        ZED_NO_MODIFY_PATH: "1",
      }),
    });
    assert.notEqual(rCheckoutManifest.status, 0, "install.sh must fail closed when ZED_LIBZED_DIR contains zed.manifest");
    assert.match(rCheckoutManifest.stderr, /error: refusing to overwrite libzed source checkout at/);
    assert.equal(await fsp.readFile(path.join(checkoutManifestOnly, "zed.manifest"), "utf8"), 'name = "libzed"\n');
    assert.equal(await fsp.readFile(path.join(checkoutManifestOnly, "SENTINEL.txt"), "utf8"), "DO_NOT_OVERWRITE_MANIFEST\n");

    // 2k. RTG negative control: mise-asdf/bin/install MUST also refuse fail-closed on source checkout!
    const rMiseCheckout = await runCmd(MISE_INSTALL_SH, [], {
      env: scrubbedEnv({
        ASDF_INSTALL_VERSION: "0.9.1",
        ASDF_INSTALL_PATH: path.join(tmpDir, "mise_checkout"),
        ZED_INSTALLER_URL: `${baseUrl}/install.sh`,
        ZED_INSTALLER_SHA256: sha256File(INSTALL_SH),
        ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good`,
        ZED_LIBZED_DIR: checkoutBoth,
      }),
    });
    assert.notEqual(rMiseCheckout.status, 0, "mise-asdf must fail closed when ZED_LIBZED_DIR points to a source checkout");
    assert.match(rMiseCheckout.stderr, /error: refusing to overwrite libzed source checkout at/);
    assert.equal(await fsp.readFile(path.join(checkoutBoth, "SENTINEL.txt"), "utf8"), "DO_NOT_OVERWRITE_BOTH\n");
    assert.equal(await fsp.readFile(path.join(checkoutBoth, ".git/HEAD"), "utf8"), "ref: refs/heads/main\n");
    assert.equal(await fsp.readFile(path.join(checkoutBoth, "zed.manifest"), "utf8"), 'name = "libzed"\n');
  } finally {
    if (server) await new Promise((resolve) => server.close(resolve));
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

// ============================================================================
// 3. Arch / AUR & Omarchy (PKGBUILD options=('!strip'), SDE clamping, build_arch_packages.sh)
// ============================================================================
test("3. AUR/Omarchy PKGBUILD (options=!strip, SDE clamping) & build_arch_packages.sh preserve 3-tier libzed", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pi80c-arch-"));
  try {
    const sampleSrc = await createSampleLibzedSrc(tmpDir);
    const rendered = await renderManifestsTo(tmpDir);

    for (const rel of ["aur/PKGBUILD", "omarchy/PKGBUILD"]) {
      const pbPath = path.join(rendered, rel);
      const pbText = await fsp.readFile(pbPath, "utf8");
      assert.ok(pbText.includes("options=('!strip')"), `${rel} must declare options=('!strip')`);
      assert.ok(pbText.includes('cp -a "$lz_src" "$lz_dst"'), `${rel} must copy lib/libzed via cp -a`);
      assert.ok(!pbText.includes("/usr/bin/lib"), `${rel} must not contain literal /usr/bin/lib`);

      const srcDir = path.join(tmpDir, `src_${rel.replace("/", "_")}`);
      const pkgDir = path.join(tmpDir, `pkg_${rel.replace("/", "_")}`);
      const top = path.join(srcDir, "zedpl-v0.9.1-x86_64-linux");
      await fsp.mkdir(path.join(top, "bin"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/backends"), { recursive: true });
      for (const b of FOUR_BINS) {
        await fsp.writeFile(path.join(top, "bin", b), `BIN_${b}`, { mode: 0o755 });
      }
      await fsp.writeFile(path.join(top, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
      await fsp.writeFile(path.join(top, "lib/zed/rt/zed_start.o"), "OBJ");
      for (const s of CANONICAL_12_STEMS) {
        await fsp.writeFile(path.join(top, `lib/zed/backends/${s}.so`), "SO", { mode: 0o755 });
      }
      await fsp.writeFile(path.join(top, "LICENSE"), "MIT\n");
      await stageLibzedViaReleaseScript(top, "x86_64-linux", sampleSrc, SDE);

      const rOk = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pbPath, srcDir, pkgDir,
      ], {
        env: scrubbedEnv({ SOURCE_DATE_EPOCH: String(SDE) }),
      });
      assert.equal(rOk.status, 0, `${rel} package() failed: ${rOk.stderr}`);

      const pkgLz = path.join(pkgDir, "usr/lib/libzed");
      const epochs = readLibzedEpochs(pkgLz, "libzed.so");
      assert.equal(epochs.maxSrc, T0);
      assert.equal(epochs.minZir, T1);
      assert.equal(epochs.libEpoch, T2);
      assert.equal(epochs.metaEpoch, T2);
      assertMonotonicEpochs(epochs, SDE, `${rel} package()`);

      // Simulate Arch makepkg clamping: any mtime > SOURCE_DATE_EPOCH gets clamped to SOURCE_DATE_EPOCH.
      // Because T0=SDE-120 < T1=SDE-60 < T2=SDE, clamping MUST NOT alter or flatten any tier!
      const clampWalk = (dir) => {
        for (const name of fs.readdirSync(dir)) {
          const full = path.join(dir, name);
          const st = fs.lstatSync(full);
          if (st.isDirectory()) clampWalk(full);
          else if (st.isFile() && Math.floor(st.mtimeMs / 1000) > SDE) {
            fs.utimesSync(full, SDE, SDE);
          }
        }
      };
      clampWalk(pkgLz);
      assertMonotonicEpochs(readLibzedEpochs(pkgLz, "libzed.so"), SDE, `${rel} post-makepkg-clamping`);

      // Negative control: missing .zed_meta fails closed
      const metaBackup = await fsp.readFile(path.join(top, "lib/libzed/.zed_meta"));
      await fsp.rm(path.join(top, "lib/libzed/.zed_meta"));
      const rNoMeta = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pbPath, srcDir, `${pkgDir}_nometa`,
      ]);
      assert.notEqual(rNoMeta.status, 0, `${rel} must fail closed when .zed_meta is missing`);
      await fsp.writeFile(path.join(top, "lib/libzed/.zed_meta"), metaBackup);
    }

    // build_arch_packages.sh --mode local --require-libzed round-trip on .pkg.tar.zst!
    const archBundle = path.join(tmpDir, "arch_bundle");
    await fsp.cp(rendered, path.join(archBundle, "dist-channels"), { recursive: true });
    await populateFullNativeTree(path.join(archBundle, "extracted"), sampleSrc, SDE);
    const archOut = path.join(tmpDir, "arch_out");
    const rArch = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local",
      "--require-pure-rt", "--require-cross", "--require-backends", "--require-libzed",
      "--tag", "v0.9.1",
      "--bundle-dir", archBundle,
      "--out-dir", archOut,
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ], {
      env: scrubbedEnv({ SOURCE_DATE_EPOCH: String(SDE) }),
    });
    assert.equal(rArch.status, 0, `build_arch_packages.sh --require-libzed failed: ${rArch.stderr}`);

    for (const arch of ["x86_64", "aarch64"]) {
      const pkgFile = path.join(archOut, arch, `zedpl-bin-0.9.1-1-${arch}.pkg.tar.zst`);
      const extDir = path.join(tmpDir, `arch_ext_${arch}`);
      await fsp.mkdir(extDir, { recursive: true });
      execFileSync("tar", ["--zstd", "-xf", pkgFile, "-C", extDir]);
      const v = await runCmd("sh", [
        PKG_LIBZED_SH, "verify",
        "--libzed-dir", path.join(extDir, "usr/lib/libzed"),
        "--stage-root", path.join(extDir, "usr"),
        "--require-embedded-meta",
        "--min-fns", "1",
        "--min-types", "0",
        "--max-epoch", String(SDE),
      ]);
      assert.equal(v.status, 0, `Arch ${arch} extracted .pkg.tar.zst failed 3-tier verify: ${v.stderr}`);
      const epochs = readLibzedEpochs(path.join(extDir, "usr/lib/libzed"), "libzed.so");
      assert.equal(epochs.maxSrc, T0);
      assert.equal(epochs.minZir, T1);
      assert.equal(epochs.libEpoch, T2);
    }

    // Negative control: removing lib/libzed causes --require-libzed to fail closed!
    await fsp.rm(path.join(archBundle, "extracted/x86_64-linux/lib/libzed"), { recursive: true, force: true });
    const rArchNoLz = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local", "--require-libzed",
      "--tag", "v0.9.1",
      "--bundle-dir", archBundle,
      "--out-dir", path.join(tmpDir, "arch_out_fail"),
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ]);
    assert.notEqual(rArchNoLz.status, 0, "build_arch_packages.sh --require-libzed must fail closed when lib/libzed missing");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

// ============================================================================
// 4. DEB/RPM (nfpm), COPR, Homebrew (live Ruby sandbox), Docker, Scoop, Choco, Nix flake
// ============================================================================
test("4. nfpm, COPR, Homebrew (live Ruby install), Dockerfile, Scoop, Chocolatey, and flake.nix preserve 3-tier libzed", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pi80c-chan-"));
  try {
    const sampleSrc = await createSampleLibzedSrc(tmpDir);
    const rendered = await renderManifestsTo(tmpDir);

    // 4a. nfpm.yaml (DEB -> /usr/lib/libzed, RPM -> /usr/lib64/libzed, type: tree, no mtime override)
    const nfpmRaw = await fsp.readFile(path.join(REPO_ROOT, "packaging/nfpm.yaml"), "utf8");
    const nfpmJson = execFileSync(
      "ruby",
      ["-ryaml", "-rjson", "-e", "puts JSON.generate(YAML.safe_load(File.read(ARGV[0]), aliases: true))", path.join(REPO_ROOT, "packaging/nfpm.yaml")],
      { encoding: "utf8" },
    );
    const nfpm = JSON.parse(nfpmJson);
    const debLz = nfpm.contents.find((c) => c.packager === "deb" && c.dst === "/usr/lib/libzed");
    const rpmLz = nfpm.contents.find((c) => c.packager === "rpm" && c.dst === "/usr/lib64/libzed");
    assert.ok(debLz && debLz.type === "tree" && debLz.src.includes("lib/libzed"), "nfpm.yaml missing DEB tree entry for /usr/lib/libzed");
    assert.ok(rpmLz && rpmLz.type === "tree" && rpmLz.src.includes("lib/libzed"), "nfpm.yaml missing RPM tree entry for /usr/lib64/libzed");
    assert.ok(!debLz.file_info?.mtime && !rpmLz.file_info?.mtime, "nfpm.yaml must NOT flatten libzed mtimes via file_info.mtime");
    assert.ok(!nfpmRaw.includes("/usr/bin/lib"), "nfpm.yaml must not contain /usr/bin/lib");

    // 4b. COPR RPM spec
    const specPath = path.join(rendered, "copr/zedpl.spec");
    const specTxt = await fsp.readFile(specPath, "utf8");
    assert.ok(specTxt.includes("%global __strip /bin/true"), "COPR spec must disable brp-strip so libzed.so mtime/section stay intact");
    assert.ok(specTxt.includes("%{_libdir}/libzed"), "COPR spec %files must own %{_libdir}/libzed");
    if (fs.existsSync("/usr/bin/rpmspec")) {
      const parsed = execFileSync("rpmspec", ["--parse", specPath], { encoding: "utf8" });
      assert.ok(parsed.includes("/usr/lib64/libzed") || parsed.includes("/usr/lib/libzed"), "rpmspec expanded COPR spec missing libzed");
    }

    // 4c. Homebrew formula — live Ruby execution of Zedpl#install + monotonic verification!
    const brewPath = path.join(rendered, "homebrew/Formula/zedpl.rb");
    execFileSync("ruby", ["-c", brewPath], { stdio: "pipe" });
    const brewStage = path.join(tmpDir, "brew_src");
    const brewPrefix = path.join(tmpDir, "brew_prefix");
    await fsp.mkdir(path.join(brewStage, "bin"), { recursive: true });
    await fsp.mkdir(path.join(brewStage, "lib/zed/rt"), { recursive: true });
    await fsp.mkdir(path.join(brewStage, "lib/zed/backends"), { recursive: true });
    for (const b of FOUR_BINS) {
      await fsp.writeFile(path.join(brewStage, "bin", b), `BIN_${b}`, { mode: 0o755 });
    }
    await fsp.writeFile(path.join(brewStage, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
    await fsp.writeFile(path.join(brewStage, "lib/zed/rt/zed_start.o"), "OBJ");
    for (const s of CANONICAL_12_STEMS) {
      await fsp.writeFile(path.join(brewStage, `lib/zed/backends/${s}.so`), "SO", { mode: 0o755 });
    }
    await stageLibzedViaReleaseScript(brewStage, "x86_64-linux", sampleSrc, SDE);

    const rubyHarness = `
      require "fileutils"
      require "pathname"
      module OS; def self.mac?; false; end; end
      class Pathname
        def install(*sources)
          FileUtils.mkdir_p(self)
          sources.flatten.each do |s|
            FileUtils.cp_r(s, self, preserve: true)
          end
        end
      end
      class Formula
        class << self
          def desc(*); end; def homepage(*); end; def version(*); end; def license(*); end
          def on_macos; end; def on_linux; end; def test(&b); end
        end
        def initialize(prefix); @prefix = Pathname.new(prefix); end
        def bin; @prefix/"bin"; end
        def lib; @prefix/"lib"; end
        def odie(msg); raise RuntimeError, msg; end
      end
      load ARGV[0]
      Dir.chdir(ARGV[1]) { Zedpl.new(ARGV[2]).install }
    `;
    const rBrew = await runCmd("ruby", ["-e", rubyHarness, brewPath, brewStage, brewPrefix], {
      env: scrubbedEnv({ SOURCE_DATE_EPOCH: String(SDE) }),
    });
    assert.equal(rBrew.status, 0, `Homebrew Zedpl#install sandbox failed: ${rBrew.stderr}`);
    const brewEpochs = readLibzedEpochs(path.join(brewPrefix, "lib/libzed"), "libzed.so");
    assert.equal(brewEpochs.maxSrc, T0);
    assert.equal(brewEpochs.minZir, T1);
    assert.equal(brewEpochs.libEpoch, T2);
    assert.equal(brewEpochs.metaEpoch, T2);
    assert.ok(!fs.existsSync(path.join(brewPrefix, "bin/lib")), "Homebrew install must never create bin/lib");

    // 4d. Dockerfile
    const dockerTxt = await fsp.readFile(path.join(REPO_ROOT, "packaging/Dockerfile"), "utf8");
    for (const tok of [
      "ARG SOURCE_DATE_EPOCH=1767225600",
      "COPY dist/oci/${TARGETARCH}/lib/libzed/ /usr/local/lib/libzed/",
      "/usr/local/lib/libzed/.zed_meta",
      "/usr/local/lib/libzed/libzed.so",
    ]) {
      assert.ok(dockerTxt.includes(tok), `Dockerfile missing token: ${tok}`);
    }

    // 4e. Scoop manifest + Chocolatey install script
    const scoopRaw = await fsp.readFile(path.join(rendered, "scoop/bucket/zedpl.json"), "utf8");
    const scoop = JSON.parse(scoopRaw);
    assert.ok(scoop.notes.includes("lib\\libzed"), "Scoop notes must document lib\\libzed");
    assert.ok(Array.isArray(scoop.post_install) && scoop.post_install.length > 5, "Scoop must define post_install 3-tier libzed verification");
    assert.ok(scoop.post_install.join("\n").includes("SetLastWriteTimeUtc"), "Scoop post_install must enforce monotonic UTC mtimes");
    assert.ok(!scoopRaw.includes("bin\\lib") && !scoopRaw.includes("bin/lib"), "Scoop manifest must never contain literal bin\\lib");

    const chocoTxt = await fsp.readFile(path.join(rendered, "chocolatey/tools/chocolateyinstall.ps1"), "utf8");
    assert.ok(chocoTxt.includes("lib\\libzed") && chocoTxt.includes("SetLastWriteTimeUtc") && chocoTxt.includes(".zed_meta"), "Chocolatey install script missing 3-tier libzed verification");
    assert.ok(!chocoTxt.includes("bin\\lib") && !chocoTxt.includes("bin/lib"), "Chocolatey install script must never contain literal bin\\lib");

    // 4f. flake.nix (version=0.9.1 & pinned bootstrapTag, live installPhase + installCheckPhase + Nix epoch=1 + negative!)
    const flakeTxt = await fsp.readFile(path.join(REPO_ROOT, "flake.nix"), "utf8");
    assert.ok(flakeTxt.includes('version = "0.9.1";'), 'flake.nix must set version = "0.9.1"');
    assert.match(flakeTxt, /bootstrapTag\s*=\s*"(?:v0\.9\.0|bootstrap-v0\.9\.1-seed)";/, 'flake.nix must pin bootstrapTag to v0.9.0 or bootstrap-v0.9.1-seed');
    assert.ok(flakeTxt.includes("dontStrip = true;"), "flake.nix must set dontStrip = true");
    assert.ok(flakeTxt.includes("--require-libzed"), "flake.nix buildPhase must pass --require-libzed");

    const zedplFlakeSlice = flakeTxt.slice(flakeTxt.indexOf('pname = "zedpl";'));
    const extractFlakePhase = (phase) => {
      const m = zedplFlakeSlice.match(new RegExp(`${phase}\\s*=\\s*''([\\s\\S]*?)'';`));
      assert.ok(m, `Could not extract ${phase} from flake.nix`);
      return m[1]
        .replaceAll("''${", "__ESC__")
        .replaceAll("${releaseTag}", "v0.9.1")
        .replaceAll("${targetId}", "x86_64-linux")
        .replaceAll("${version}", "0.9.1")
        .replaceAll('${if pkgs.stdenv.isDarwin then ".dylib" else ".so"}', ".so")
        .replaceAll("__ESC__", "${")
        .replaceAll("runHook preInstallCheck", ":")
        .replaceAll("runHook postInstallCheck", ":")
        .replaceAll("runHook preInstall", ":")
        .replaceAll("runHook postInstall", ":");
    };
    const nixWork = path.join(tmpDir, "nix_work");
    const nixStage = path.join(nixWork, "dist/stage/zedpl-v0.9.1-x86_64-linux");
    const nixOut = path.join(tmpDir, "nix_out");
    await fsp.mkdir(path.join(nixStage, "bin"), { recursive: true });
    await fsp.mkdir(path.join(nixStage, "lib/zed/rt"), { recursive: true });
    await fsp.mkdir(path.join(nixStage, "lib/zed/backends"), { recursive: true });
    await fsp.mkdir(nixOut, { recursive: true });
    for (const b of FOUR_BINS) {
      await fsp.writeFile(path.join(nixStage, "bin", b), `#!/usr/bin/env sh\necho "${b} 0.9.1"\n`, { mode: 0o755 });
    }
    await fsp.writeFile(path.join(nixStage, "lib/zed/rt/libzed_rt_pure.a"), "!<arch>\n");
    await fsp.writeFile(path.join(nixStage, "lib/zed/rt/zed_start.o"), "OBJ");
    for (const s of CANONICAL_12_STEMS) {
      await fsp.writeFile(path.join(nixStage, `lib/zed/backends/${s}.so`), "SO", { mode: 0o755 });
    }
    await stageLibzedViaReleaseScript(nixStage, "x86_64-linux", sampleSrc, SDE);

    const nixEnv = scrubbedEnv({ out: nixOut, PWD: nixWork, SOURCE_DATE_EPOCH: String(SDE) });
    const rNixInst = await runCmd("bash", ["-euo", "pipefail", "-c", extractFlakePhase("installPhase")], { cwd: nixWork, env: nixEnv });
    assert.equal(rNixInst.status, 0, `flake.nix installPhase failed: ${rNixInst.stderr}`);
    const rNixChk = await runCmd("bash", ["-euo", "pipefail", "-c", extractFlakePhase("installCheckPhase")], { cwd: nixWork, env: nixEnv });
    assert.equal(rNixChk.status, 0, `flake.nix installCheckPhase failed: ${rNixChk.stderr}`);
    const nixEpochs = readLibzedEpochs(path.join(nixOut, "lib/libzed"), "libzed.so");
    assert.equal(nixEpochs.maxSrc, T0);
    assert.equal(nixEpochs.minZir, T1);
    assert.equal(nixEpochs.libEpoch, T2);

    // Negative control: invert mtime in $out/lib/libzed -> installCheckPhase must fail closed!
    await fsp.utimes(path.join(nixOut, "lib/libzed/src/core/identity.zed"), T2 + 60, T2 + 60);
    const rNixInv = await runCmd("bash", ["-euo", "pipefail", "-c", extractFlakePhase("installCheckPhase")], { cwd: nixWork, env: nixEnv });
    assert.notEqual(rNixInv.status, 0, "flake.nix installCheckPhase must fail closed on inverted mtime");

    // Nix store epoch=1 normalization fallback: passes when .zed_meta has valid monotonic receipts!
    for (const rel of ["src/core/identity.zed", "src/math/add.zed", "zir/core/identity.zir", "zir/math/add.zir", "libzed.so", ".zed_meta"]) {
      await fsp.utimes(path.join(nixOut, "lib/libzed", rel), 1, 1);
    }
    const rNixEpoch1 = await runCmd("bash", ["-euo", "pipefail", "-c", extractFlakePhase("installCheckPhase")], { cwd: nixWork, env: nixEnv });
    assert.equal(rNixEpoch1.status, 0, `flake.nix installCheckPhase must support Nix store epoch=1 normalization with valid .zed_meta: ${rNixEpoch1.stderr}`);
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});

// ============================================================================
// 5. npm (@zedpl/cli + postinstall timestamp restoration) & PyPI Wheels (ZIP DOS mtimes)
// ============================================================================
test("5. npm (postinstall mtime restore) & PyPI wheels (per-entry ZIP DOS mtimes) preserve 3-tier libzed", async () => {
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "zed-pi80c-npm-pypi-"));
  try {
    const sampleSrc = await createSampleLibzedSrc(tmpDir);
    const binRoot = path.join(tmpDir, "extracted");
    await populateFullNativeTree(binRoot, sampleSrc, SDE);

    // 5a. npm pack_and_smoke_test_npm.sh --require-libzed (proves npm pack + npm install + postinstall restores T0 < T1 < T2!)
    const npmOut = path.join(tmpDir, "npm_pkgs");
    const npmTgz = path.join(tmpDir, "npm_tgz");
    const rNpm = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/npm/pack_and_smoke_test_npm.sh"),
      "v0.9.1", binRoot, npmOut, npmTgz,
      "--require-pure-rt", "--require-cross", "--require-backends", "--require-libzed",
    ], {
      env: scrubbedEnv({ SOURCE_DATE_EPOCH: String(SDE) }),
    });
    assert.equal(rNpm.status, 0, `pack_and_smoke_test_npm.sh --require-libzed failed: ${rNpm.stderr}`);

    // 5b. PyPI build_wheels.mjs + verify_wheels.mjs --require-libzed
    const whlOut = path.join(tmpDir, "pypi_wheels");
    const rBuildWhl = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", binRoot, whlOut,
      "--require-pure-rt", "--require-cross", "--require-backends", "--require-libzed",
    ], {
      env: scrubbedEnv({ SOURCE_DATE_EPOCH: String(SDE) }),
    });
    assert.equal(rBuildWhl.status, 0, `build_wheels.mjs --require-libzed failed: ${rBuildWhl.stderr}`);

    const rVerifyWhl = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/verify_wheels.mjs"),
      "v0.9.1", whlOut,
      "--require-pure-rt", "--require-cross", "--require-backends", "--require-libzed",
    ], {
      env: scrubbedEnv({ SOURCE_DATE_EPOCH: String(SDE) }),
    });
    assert.equal(rVerifyWhl.status, 0, `verify_wheels.mjs --require-libzed failed: ${rVerifyWhl.stderr}`);

    // Extract Linux wheel via unzip and confirm filesystem mtimes after extraction ALSO satisfy T0 < T1 < T2!
    const linuxWhl = path.join(whlOut, "zedpl-0.9.1-py3-none-manylinux_2_34_x86_64.whl");
    const whlExt = path.join(tmpDir, "whl_ext");
    await fsp.mkdir(whlExt, { recursive: true });
    execFileSync("unzip", ["-q", linuxWhl, "-d", whlExt], { env: scrubbedEnv({ TZ: "UTC" }) });
    const whlEpochs = readLibzedEpochs(path.join(whlExt, "zedpl-0.9.1.data/data/lib/libzed"), "libzed.so");
    assert.equal(whlEpochs.maxSrc, T0, "PyPI wheel extracted src mtime must equal SDE-120");
    assert.equal(whlEpochs.minZir, T1, "PyPI wheel extracted zir mtime must equal SDE-60");
    assert.equal(whlEpochs.libEpoch, T2, "PyPI wheel extracted libzed.so mtime must equal SDE");
    assert.equal(whlEpochs.metaEpoch, T2, "PyPI wheel extracted .zed_meta mtime must equal SDE");

    // 5c. Negative control: corrupt ZIP central-directory DOS timestamp of a src/*.zed entry to equal T2 -> verify_wheels.mjs MUST fail closed!
    const badWhlDir = path.join(tmpDir, "pypi_bad_mtime");
    await fsp.cp(whlOut, badWhlDir, { recursive: true });
    const badWhlPath = path.join(badWhlDir, "zedpl-0.9.1-py3-none-manylinux_2_34_x86_64.whl");
    const rawWhl = Buffer.from(await fsp.readFile(badWhlPath));
    // Locate EOCD & CDH entry for src/core/identity.zed and overwrite its DOS time/date with T2!
    let eocdOff = -1;
    for (let i = rawWhl.length - 22; i >= Math.max(0, rawWhl.length - 65557); i--) {
      if (rawWhl.readUInt32LE(i) === 0x06054b50) { eocdOff = i; break; }
    }
    assert.ok(eocdOff >= 0);
    const cdCount = rawWhl.readUInt16LE(eocdOff + 10);
    let cdOff = rawWhl.readUInt32LE(eocdOff + 16);
    let patched = false;
    // Read T2 dosTime/dosDate from .zed_meta CDH first
    let t2DosTime = 0;
    let t2DosDate = 0;
    {
      let scan = cdOff;
      for (let i = 0; i < cdCount; i++) {
        const nl = rawWhl.readUInt16LE(scan + 28);
        const el = rawWhl.readUInt16LE(scan + 30);
        const cl = rawWhl.readUInt16LE(scan + 32);
        const name = rawWhl.subarray(scan + 46, scan + 46 + nl).toString("utf8");
        if (name.endsWith("/lib/libzed/.zed_meta")) {
          t2DosTime = rawWhl.readUInt16LE(scan + 12);
          t2DosDate = rawWhl.readUInt16LE(scan + 14);
          break;
        }
        scan += 46 + nl + el + cl;
      }
    }
    for (let i = 0; i < cdCount; i++) {
      const nl = rawWhl.readUInt16LE(cdOff + 28);
      const el = rawWhl.readUInt16LE(cdOff + 30);
      const cl = rawWhl.readUInt16LE(cdOff + 32);
      const name = rawWhl.subarray(cdOff + 46, cdOff + 46 + nl).toString("utf8");
      if (name.endsWith("/lib/libzed/src/core/identity.zed")) {
        rawWhl.writeUInt16LE(t2DosTime, cdOff + 12);
        rawWhl.writeUInt16LE(t2DosDate, cdOff + 14);
        patched = true;
        break;
      }
      cdOff += 46 + nl + el + cl;
    }
    assert.ok(patched, "failed to patch src/core/identity.zed CDH timestamp for negative control");
    await fsp.writeFile(badWhlPath, rawWhl);

    const rBadWhl = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/verify_wheels.mjs"),
      "v0.9.1", badWhlDir, "--require-libzed",
    ]);
    assert.notEqual(rBadWhl.status, 0, "verify_wheels.mjs must fail closed on flattened/inverted libzed ZIP mtimes");
    assert.match(rBadWhl.stderr, /ZIP mtime violation/i);

    // 5d. Negative control: missing lib/libzed fails both build_npm_packages.mjs & build_wheels.mjs under --require-libzed
    await fsp.rm(path.join(binRoot, "x86_64-linux/lib/libzed"), { recursive: true, force: true });
    const rNpmFail = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/npm/build_npm_packages.mjs"),
      "v0.9.1", binRoot, path.join(tmpDir, "npm_fail"), "--require-libzed",
    ]);
    assert.notEqual(rNpmFail.status, 0, "build_npm_packages.mjs --require-libzed must fail closed when lib/libzed missing");
    const rWhlFail = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", binRoot, path.join(tmpDir, "whl_fail"), "--require-libzed",
    ]);
    assert.notEqual(rWhlFail.status, 0, "build_wheels.mjs --require-libzed must fail closed when lib/libzed missing");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
});
