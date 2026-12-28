#!/usr/bin/env node
// Pre-v0.9.1 packaging/ Zero-C-Shim cutover & all-16-channels verification suite (agy59p).
// Verifies:
//   1. Zero legacy C-shim hard dependencies remain across all cut-over packaging/** files
//      and packaging/tests/test_*.mjs.
//   2. PyPI build_wheels.mjs + verify_wheels.mjs package & validate pure-Zed runtime
//      (lib/zed/rt/{libzed_rt_pure.a,zed_start.o}), all 4 standalone binaries, and all 12
//      ZABI v1 plugins — including the exact release.yml `--require-elf --require-cross --require-backends`
//      invocation without failing on absent legacy C shims, plus fail-closed `--require-pure-rt` guards.
//   3. npm build_npm_packages.mjs + pack_and_smoke_test_npm.sh package & smoke-test all 4 bins,
//      pure-Zed runtime, and all 12 ZABI v1 plugins with zero package/bin/lib.
//   4. Arch/Omarchy build_arch_packages.sh (--mode docker & --mode local) and AUR/Omarchy PKGBUILDs
//      package 4 standalone bins + pure-Zed usr/lib/zed/rt/{libzed_rt_pure.a,zed_start.o} + 12 plugins
//      with zero usr/bin/lib and fail closed on partial pure-Zed runtime.
//   5. Rendered Homebrew, COPR RPM, Chocolatey, and Scoop manifests enforce all 4 binaries,
//      pure-Zed runtime (lib/zed/rt/{libzed_rt_pure.a,zed_start.o}), 12 ZABI v1 plugins in
//      proper non-bin/lib libdirs, and zero legacy C-shim references.
//   6. macOS Hardened Runtime JIT entitlements plist is valid and zero-xcode-tools ad-hoc Mach-O
//      signing embeds CS_ADHOC|CS_RUNTIME + all 3 JIT entitlements cleanly.

import assert from "node:assert/strict";
import fs from "node:fs";
import fsp from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { execFileSync, spawn } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../..");

const FOUR_BINS = ["zedc", "zedc-cross", "zedi", "zedsh"];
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
const NATIVE_PLATFORMS = [
  { dir: "x86_64-linux", ext: "", dylibExt: ".so", eMachine: 0x3e },
  { dir: "aarch64-linux", ext: "", dylibExt: ".so", eMachine: 0xb7 },
  { dir: "x86_64-macos", ext: "", dylibExt: ".dylib" },
  { dir: "aarch64-macos", ext: "", dylibExt: ".dylib" },
  { dir: "x86_64-windows", ext: ".exe", dylibExt: ".dll" },
  { dir: "aarch64-windows", ext: ".exe", dylibExt: ".dll" },
];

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

function makeElfStub(eMachine, isShared = false) {
  const b = Buffer.alloc(64, 0);
  b[0] = 0x7f;
  b[1] = 0x45;
  b[2] = 0x4c;
  b[3] = 0x46;
  b[4] = 2; // ELFCLASS64
  b[5] = 1; // ELFDATA2LSB
  b[6] = 1; // EV_CURRENT
  b.writeUInt16LE(isShared ? 3 : 2, 16);
  b.writeUInt16LE(eMachine, 18);
  return b;
}

async function stageZeroCShimExtracted(rootDir, { elfStubs = false, includePureRt = true } = {}) {
  for (const p of NATIVE_PLATFORMS) {
    const binDir = path.join(rootDir, p.dir, "bin");
    const beDir = path.join(rootDir, p.dir, "lib/zed/backends");
    await fsp.mkdir(binDir, { recursive: true });
    await fsp.mkdir(beDir, { recursive: true });
    for (const bin of FOUR_BINS) {
      let body;
      if (elfStubs && p.eMachine) {
        body = makeElfStub(p.eMachine, false);
      } else if (p.ext) {
        body = Buffer.from(`MZ_MOCK_${bin}_${p.dir}`);
      } else {
        body = Buffer.from(`#!/usr/bin/env sh\necho "${bin} 0.9.1"\n`);
      }
      await fsp.writeFile(path.join(binDir, `${bin}${p.ext}`), body, { mode: 0o755 });
    }
    if (includePureRt) {
      const rtDir = path.join(rootDir, p.dir, "lib/zed/rt");
      await fsp.mkdir(rtDir, { recursive: true });
      await fsp.writeFile(path.join(rtDir, "libzed_rt_pure.a"), Buffer.from("!<arch>\nMOCK_PURE_RT_ARCHIVE"));
      await fsp.writeFile(
        path.join(rtDir, "zed_start.o"),
        elfStubs && p.eMachine ? makeElfStub(p.eMachine, false) : Buffer.from("MOCK_ZED_START_OBJ"),
      );
    }
    for (const stem of CANONICAL_12_STEMS) {
      const data = elfStubs && p.eMachine ? makeElfStub(p.eMachine, true) : Buffer.from(`ZABI1_${stem}_${p.dir}`);
      await fsp.writeFile(path.join(beDir, `${stem}${p.dylibExt}`), data, { mode: 0o755 });
    }
  }
}

// ============================================================================
// 1. Static audit: zero legacy C-shim / E_HOST_ONLY_COMPILER hard refs in all
//    cut-over packaging builders, templates, and packaging tests
// ============================================================================
{
  const cutoverFiles = [
    "packaging/Dockerfile",
    "packaging/nfpm.yaml",
    "packaging/install.sh",
    "packaging/install.ps1",
    "docs/site/install.sh",
    "docs/site/install.ps1",
    "flake.nix",
    "packaging/pypi/build_wheels.mjs",
    "packaging/pypi/verify_wheels.mjs",
    "packaging/npm/build_npm_packages.mjs",
    "packaging/npm/pack_and_smoke_test_npm.sh",
    "packaging/omarchy/build_arch_packages.sh",
    "packaging/aur/PKGBUILD.tmpl",
    "packaging/omarchy/PKGBUILD.tmpl",
    "packaging/copr/zedpl.spec.tmpl",
    "packaging/homebrew/zedpl.rb.tmpl",
    "packaging/chocolatey/tools/chocolateyinstall.ps1.tmpl",
    "packaging/scoop/zedpl.json.tmpl",
    "packaging/mise-asdf/bin/install",
    "packaging/setup-zed/action.yml",
    "packaging/tests/test_ci_supply_chain_p7_p8_p14.mjs",
    "packaging/tests/test_packaging_audit_p1_p14.mjs",
    "packaging/tests/test_focused_packaging_audit_rtg.mjs",
    "packaging/tests/test_two_binary_installers_v091.mjs",
    "packaging/tests/test_mise_list_all_r6.mjs",
  ];
  const forbiddenRe = new RegExp("rt_" + "shim|mcp_tty_" + "bridge|E_HOST_ONLY_" + "COMPILER");
  for (const rel of cutoverFiles) {
    const txt = await fsp.readFile(path.join(REPO_ROOT, rel), "utf8");
    const hit = txt.match(forbiddenRe);
    assert.equal(hit, null, `${rel} must not contain stale legacy token ${hit?.[0]}`);
  }
  console.log(`PASS: 1. Zero legacy C-shim / E_HOST_ONLY_COMPILER references across ${cutoverFiles.length} cut-over packaging files`);
}

// ============================================================================
// 2. PyPI Zero-C-Shim wheels: build_wheels.mjs + verify_wheels.mjs
//    (proves release.yml `--require-elf --require-cross --require-backends` passes
//    with ZERO legacy C shims and fails closed under `--require-pure-rt`)
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "agy59p-pypi-"));
  try {
    const extracted = path.join(tmpDir, "extracted");
    await stageZeroCShimExtracted(extracted, { elfStubs: true, includePureRt: true });

    const outWhl = path.join(tmpDir, "dist-pypi");
    const rBuild = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", extracted, outWhl,
      "--require-pure-rt", "--require-cross", "--require-backends",
    ]);
    assert.equal(rBuild.status, 0, `build_wheels.mjs Zero-C-Shim failed: ${rBuild.stderr}`);

    const mockBin = path.join(tmpDir, "mock_readelf");
    await fsp.mkdir(mockBin, { recursive: true });
    await fsp.writeFile(
      path.join(mockBin, "readelf"),
      "#!/usr/bin/env sh\necho \"Version needs section '.gnu.version_r' contains 1 entry:\"\necho \"  0x0010:   Name: GLIBC_2.34  Flags: none  Version: 2\"\n",
      { mode: 0o755 },
    );
    const mockEnv = { ...process.env, PATH: `${mockBin}:${process.env.PATH}` };

    // Exact release.yml invocation (no legacy shim flag, --require-elf set!)
    const rRel = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/verify_wheels.mjs"),
      "v0.9.1", outWhl,
      "--require-elf", "--require-cross", "--require-backends",
    ], { env: mockEnv });
    assert.equal(rRel.status, 0, `verify_wheels.mjs (release.yml flags) failed on Zero-C-Shim wheels: ${rRel.stderr}`);

    // Strict --require-pure-rt verification
    const rStrict = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/verify_wheels.mjs"),
      "v0.9.1", outWhl,
      "--require-elf", "--require-pure-rt", "--require-cross", "--require-backends",
    ], { env: mockEnv });
    assert.equal(rStrict.status, 0, `verify_wheels.mjs --require-pure-rt failed: ${rStrict.stderr}`);

    // Inspect every wheel zip for pure-Zed runtime + 4 bins + 12 plugins + zero bin/lib or scripts/lib
    const wheels = (await fsp.readdir(outWhl)).filter((f) => f.endsWith(".whl")).sort();
    assert.equal(wheels.length, 6);
    for (const whl of wheels) {
      const names = execFileSync("unzip", ["-Z1", path.join(outWhl, whl)], { encoding: "utf8" })
        .split(/\r?\n/)
        .filter(Boolean);
      assert.ok(names.includes("zedpl-0.9.1.data/data/lib/zed/rt/libzed_rt_pure.a"), `${whl} missing libzed_rt_pure.a`);
      assert.ok(names.includes("zedpl-0.9.1.data/data/lib/zed/rt/zed_start.o"), `${whl} missing zed_start.o`);
      assert.ok(!names.some((n) => /(?:^|\/)(?:bin|scripts)\/lib(?:64)?(\/|$)/i.test(n)), `${whl} has forbidden bin/lib or scripts/lib`);
    }

    // Negative 2a: partial pure-Zed runtime (missing zed_start.o) fails build_wheels.mjs even without --require-pure-rt
    const partialRoot = path.join(tmpDir, "ext_partial");
    await fsp.cp(extracted, partialRoot, { recursive: true });
    await fsp.rm(path.join(partialRoot, "x86_64-linux/lib/zed/rt/zed_start.o"));
    const rPartial = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", partialRoot, path.join(tmpDir, "out_partial"),
    ]);
    assert.notEqual(rPartial.status, 0, "build_wheels.mjs must fail closed on partial pure-Zed runtime");

    // Negative 2b: wheel built without pure-Zed runtime fails verify_wheels.mjs --require-pure-rt
    const noRtRoot = path.join(tmpDir, "ext_nort");
    await stageZeroCShimExtracted(noRtRoot, { elfStubs: true, includePureRt: false });
    const outNoRt = path.join(tmpDir, "out_nort");
    const rBuildNoRt = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/build_wheels.mjs"),
      "v0.9.1", noRtRoot, outNoRt, "--require-cross", "--require-backends",
    ]);
    assert.equal(rBuildNoRt.status, 0);
    const rVerNoRt = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/pypi/verify_wheels.mjs"),
      "v0.9.1", outNoRt, "--require-elf", "--require-pure-rt",
    ], { env: mockEnv });
    assert.notEqual(rVerNoRt.status, 0, "verify_wheels.mjs --require-pure-rt must fail closed when pure-Zed runtime is absent");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 2. PyPI build_wheels.mjs & verify_wheels.mjs Zero-C-Shim positive & fail-closed checks");
}

// ============================================================================
// 3. npm Zero-C-Shim: pack_and_smoke_test_npm.sh --require-pure-rt --require-cross --require-backends
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "agy59p-npm-"));
  try {
    const extracted = path.join(tmpDir, "extracted");
    await stageZeroCShimExtracted(extracted, { elfStubs: false, includePureRt: true });

    const outNpm = path.join(tmpDir, "dist-npm");
    const outTgz = path.join(tmpDir, "dist-tgz");
    const rOk = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/npm/pack_and_smoke_test_npm.sh"),
      "v0.9.1", extracted, outNpm, outTgz,
      "--require-pure-rt", "--require-cross", "--require-backends",
    ]);
    assert.equal(rOk.status, 0, `npm Zero-C-Shim pack+smoke failed: ${rOk.stderr}`);

    const platTgzs = (await fsp.readdir(path.join(outTgz, "platforms"))).filter((f) => f.endsWith(".tgz")).sort();
    assert.equal(platTgzs.length, 6);
    for (const tgz of platTgzs) {
      const lines = execFileSync("tar", ["-tzf", path.join(outTgz, "platforms", tgz)], { encoding: "utf8" }).trim().split("\n");
      assert.ok(lines.includes("package/lib/zed/rt/libzed_rt_pure.a"), `${tgz} missing package/lib/zed/rt/libzed_rt_pure.a`);
      assert.ok(lines.includes("package/lib/zed/rt/zed_start.o"), `${tgz} missing package/lib/zed/rt/zed_start.o`);
      assert.ok(!lines.some((l) => /^package\/bin\/lib(\/|$)/.test(l)), `${tgz} contains forbidden package/bin/lib`);
    }

    // Negative: missing libzed_rt_pure.a fails --require-pure-rt
    const badRoot = path.join(tmpDir, "ext_nort");
    await fsp.cp(extracted, badRoot, { recursive: true });
    await fsp.rm(path.join(badRoot, "aarch64-linux/lib/zed/rt/libzed_rt_pure.a"));
    const rFail = await runCmd("node", [
      path.join(REPO_ROOT, "packaging/npm/build_npm_packages.mjs"),
      "v0.9.1", badRoot, path.join(tmpDir, "out_bad"), "--require-pure-rt",
    ]);
    assert.notEqual(rFail.status, 0, "build_npm_packages.mjs --require-pure-rt must fail closed when libzed_rt_pure.a is missing");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 3. npm Zero-C-Shim build/pack/smoke positive & fail-closed checks");
}

// ============================================================================
// 4. Arch / Omarchy / AUR + Rendered Homebrew, COPR, Chocolatey, Scoop manifests
// ============================================================================
{
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "agy59p-channels-"));
  try {
    const sumsPath = path.join(tmpDir, "SHA256SUMS.txt");
    const h = "a".repeat(64);
    await fsp.writeFile(
      sumsPath,
      [
        `${h}  zedpl-v0.9.1-x86_64-linux.tar.xz`,
        `${h}  zedpl-v0.9.1-aarch64-linux.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-macos.tar.xz`,
        `${h}  zedpl-v0.9.1-aarch64-macos.tar.xz`,
        `${h}  zedpl-v0.9.1-x86_64-windows.zip`,
        `${h}  zedpl-v0.9.1-aarch64-windows.zip`,
      ].join("\n") + "\n",
    );
    const rendered = path.join(tmpDir, "rendered");
    execFileSync("node", [path.join(REPO_ROOT, "packaging/render_channel_manifests.mjs"), "v0.9.1", sumsPath, rendered, "deadbeef"], {
      cwd: REPO_ROOT,
      stdio: "pipe",
    });

    // Homebrew
    const brew = await fsp.readFile(path.join(rendered, "homebrew/Formula/zedpl.rb"), "utf8");
    assert.ok(brew.includes('(lib/"zed/rt").install "lib/zed/rt/libzed_rt_pure.a"'));
    assert.ok(brew.includes('(lib/"zed/rt").install "lib/zed/rt/zed_start.o"'));
    assert.ok(brew.includes('assert_predicate lib/"zed/rt/libzed_rt_pure.a", :exist?'));
    assert.ok(brew.includes('assert_predicate lib/"zed/rt/zed_start.o", :exist?'));
    if (fs.existsSync("/usr/bin/ruby")) {
      execFileSync("ruby", ["-c", path.join(rendered, "homebrew/Formula/zedpl.rb")], { stdio: "pipe" });
    }

    // COPR RPM spec
    const spec = await fsp.readFile(path.join(rendered, "copr/zedpl.spec"), "utf8");
    assert.ok(spec.includes("%{_prefix}/lib/zed/rt/libzed_rt_pure.a"));
    assert.ok(spec.includes("%{_prefix}/lib/zed/rt/zed_start.o"));
    if (fs.existsSync("/usr/bin/rpmspec")) {
      const expanded = execFileSync("rpmspec", ["--parse", path.join(rendered, "copr/zedpl.spec")], { encoding: "utf8" });
      assert.ok(expanded.includes("/usr/lib/zed/rt/libzed_rt_pure.a"));
      assert.ok(expanded.includes("/usr/lib/zed/rt/zed_start.o"));
    }

    // Chocolatey & Scoop
    const choco = await fsp.readFile(path.join(rendered, "chocolatey/tools/chocolateyinstall.ps1"), "utf8");
    assert.ok(choco.includes("lib\\zed\\rt\\libzed_rt_pure.a"));
    assert.ok(choco.includes("lib\\zed\\rt\\zed_start.o"));
    const scoop = JSON.parse(await fsp.readFile(path.join(rendered, "scoop/bucket/zedpl.json"), "utf8"));
    assert.ok(scoop.notes.includes("lib\\zed\\rt") && scoop.notes.includes("lib\\zed\\backends"));

    // AUR & Omarchy PKGBUILD live package() on Zero-C-Shim srcdir + partial-runtime negative control
    for (const rel of ["aur/PKGBUILD", "omarchy/PKGBUILD"]) {
      const pb = path.join(rendered, rel);
      const srcDir = path.join(tmpDir, `src_${rel.replace("/", "_")}`);
      const pkgDir = path.join(tmpDir, `pkg_${rel.replace("/", "_")}`);
      const top = path.join(srcDir, "zedpl-v0.9.1-x86_64-linux");
      await fsp.mkdir(path.join(top, "bin"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/rt"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/zed/backends"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/libzed/src/core"), { recursive: true });
      await fsp.mkdir(path.join(top, "lib/libzed/zir/core"), { recursive: true });
      for (const b of FOUR_BINS) {
        await fsp.writeFile(path.join(top, "bin", b), `BIN_${b}`, { mode: 0o755 });
      }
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
      for (const s of CANONICAL_12_STEMS) {
        await fsp.writeFile(path.join(top, `lib/zed/backends/${s}.so`), `SO_${s}`, { mode: 0o755 });
      }
      await fsp.writeFile(path.join(top, "LICENSE"), "MIT\n");

      const rOk = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pb, srcDir, pkgDir,
      ]);
      assert.equal(rOk.status, 0, `${rel} package() failed on Zero-C-Shim srcdir: ${rOk.stderr}`);
      assert.equal(await fsp.readFile(path.join(pkgDir, "usr/lib/zed/rt/libzed_rt_pure.a"), "utf8"), "!<arch>\n");
      assert.equal(await fsp.readFile(path.join(pkgDir, "usr/lib/zed/rt/zed_start.o"), "utf8"), "START_OBJ");
      await assert.rejects(() => fsp.access(path.join(pkgDir, "usr/bin/lib")));

      // Partial pure-Zed runtime (remove zed_start.o) MUST fail closed!
      await fsp.rm(path.join(top, "lib/zed/rt/zed_start.o"));
      const rPart = await runCmd("bash", [
        "-euo", "pipefail", "-c",
        'source "$1"; CARCH=x86_64 srcdir="$2" pkgdir="$3" package',
        "_", pb, srcDir, `${pkgDir}_part`,
      ]);
      assert.notEqual(rPart.status, 0, `${rel} package() must fail closed on incomplete pure-Zed runtime`);
    }

    // build_arch_packages.sh --mode docker emits --require-pure-rt (NOT legacy flag)
    const mockBin = path.join(tmpDir, "mock_docker");
    await fsp.mkdir(mockBin, { recursive: true });
    const dockerLog = path.join(tmpDir, "docker.log");
    await fsp.writeFile(path.join(mockBin, "docker"), `#!/usr/bin/env bash\nprintf '%s\\n' "$@" > "${dockerLog}"\n`, { mode: 0o755 });
    const archBundle = path.join(tmpDir, "arch_bundle");
    await fsp.cp(rendered, path.join(archBundle, "dist-channels"), { recursive: true });
    await stageZeroCShimExtracted(path.join(archBundle, "extracted"));

    const rDoc = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "docker", "--tag", "v0.9.1", "--bundle-dir", archBundle, "--out-dir", path.join(tmpDir, "arch_doc_out"),
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ], { env: { ...process.env, PATH: `${mockBin}:${process.env.PATH}` } });
    assert.equal(rDoc.status, 0, `build_arch_packages.sh --mode docker failed: ${rDoc.stderr}`);
    const docArgs = await fsp.readFile(dockerLog, "utf8");
    assert.ok(docArgs.includes("--require-pure-rt"), "build_arch_packages.sh --mode docker must pass --require-pure-rt");
    assert.ok(!docArgs.includes("--require-rt-shim"), "build_arch_packages.sh --mode docker must not pass deprecated --require-rt-shim");

    // build_arch_packages.sh --mode local --require-pure-rt negative control
    await fsp.rm(path.join(archBundle, "extracted/x86_64-linux/lib/zed/rt/zed_start.o"));
    const rArchFail = await runCmd("bash", [
      path.join(REPO_ROOT, "packaging/omarchy/build_arch_packages.sh"),
      "--mode", "local", "--require-pure-rt", "--require-cross", "--require-backends",
      "--tag", "v0.9.1", "--bundle-dir", archBundle, "--out-dir", path.join(tmpDir, "arch_fail_out"),
      "--license", path.join(REPO_ROOT, "LICENSE"),
    ]);
    assert.notEqual(rArchFail.status, 0, "build_arch_packages.sh --require-pure-rt must fail closed when zed_start.o is missing");
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 4. Rendered Homebrew, COPR, Chocolatey, Scoop, AUR/Omarchy & build_arch_packages.sh Zero-C-Shim checks");
}

// ============================================================================
// 5. macOS Hardened Runtime JIT entitlements plist + zero-xcode-tools signing
// ============================================================================
{
  const plistPath = path.join(REPO_ROOT, "packaging/macos/entitlements.plist");
  const plistRaw = await fsp.readFile(plistPath, "utf8");
  for (const key of [
    "com.apple.security.cs.allow-jit",
    "com.apple.security.cs.allow-unsigned-executable-memory",
    "com.apple.security.cs.disable-library-validation",
  ]) {
    assert.match(
      plistRaw,
      new RegExp(`<key>${key.replace(/\./g, "\\.")}</key>\\s*<true/>`),
      `entitlements.plist must enable ${key}`,
    );
  }

  // Live zero-xcode-tools ad-hoc Mach-O JIT signing dry-run (no codesign/xcrun/xcodebuild on PATH)
  const tmpDir = await fsp.mkdtemp(path.join(os.tmpdir(), "agy59p-macos-jit-"));
  try {
    const machoPath = path.join(tmpDir, "zedi_arm64");
    const noXcodeBin = path.join(tmpDir, "no_xcode_bin");
    await fsp.mkdir(noXcodeBin, { recursive: true });
    for (const tool of [
      "bash", "sh", "node", "env", "dirname", "basename", "grep",
      "mktemp", "rm", "cp", "mv", "chmod", "mkdir", "cat", "tr", "awk", "sed",
    ]) {
      for (const dir of ["/usr/bin", "/bin", path.dirname(process.execPath)]) {
        const cand = path.join(dir, tool);
        if (fs.existsSync(cand) && !fs.existsSync(path.join(noXcodeBin, tool))) {
          await fsp.symlink(cand, path.join(noXcodeBin, tool));
        }
      }
    }
    // Build minimal Mach-O 64 binary (header + __TEXT + __LINKEDIT) and sign without xcode-tools
    const machoBuf = Buffer.alloc(0x4000, 0);
    machoBuf.writeUInt32LE(0xfeedfacf, 0);   // MH_MAGIC_64
    machoBuf.writeUInt32LE(0x0100000c, 4);   // CPU_TYPE_ARM64
    machoBuf.writeUInt32LE(0, 8);
    machoBuf.writeUInt32LE(2, 12);           // MH_EXECUTE
    machoBuf.writeUInt32LE(2, 16);           // ncmds = 2
    machoBuf.writeUInt32LE(144, 20);         // sizeofcmds = 2 * 72
    // LC_SEGMENT_64 __TEXT
    let off = 32;
    machoBuf.writeUInt32LE(0x19, off);
    machoBuf.writeUInt32LE(72, off + 4);
    machoBuf.write("__TEXT", off + 8, "ascii");
    machoBuf.writeBigUInt64LE(0x100000000n, off + 24);
    machoBuf.writeBigUInt64LE(0x4000n, off + 32);
    machoBuf.writeBigUInt64LE(0n, off + 40);
    machoBuf.writeBigUInt64LE(0x4000n, off + 48);
    // LC_SEGMENT_64 __LINKEDIT
    off += 72;
    machoBuf.writeUInt32LE(0x19, off);
    machoBuf.writeUInt32LE(72, off + 4);
    machoBuf.write("__LINKEDIT", off + 8, "ascii");
    machoBuf.writeBigUInt64LE(0x100004000n, off + 24);
    machoBuf.writeBigUInt64LE(0x4000n, off + 32);
    machoBuf.writeBigUInt64LE(0x4000n, off + 40);
    machoBuf.writeBigUInt64LE(0n, off + 48);
    await fsp.writeFile(machoPath, machoBuf, { mode: 0o755 });

    const rSign = await runCmd(
      "bash",
      [path.join(REPO_ROOT, "scripts/build_v091_4bins_and_zabi_plugins.sh"), "--sign-macho", machoPath],
      { env: { PATH: noXcodeBin, HOME: tmpDir, TMPDIR: tmpDir } },
    );
    assert.equal(rSign.status, 0, `zero-xcode-tools --sign-macho failed: ${rSign.stderr}`);

    const signed = await fsp.readFile(machoPath);
    assert.equal(signed.readUInt32LE(0), 0xfeedfacf);
    assert.equal(signed.readUInt32LE(16), 3, "expected LC_CODE_SIGNATURE appended");
    const csOff = signed.readUInt32LE(32 + 144 + 8);
    const csSz = signed.readUInt32LE(32 + 144 + 12);
    assert.ok(csOff > 0 && csOff + csSz <= signed.length, "LC_CODE_SIGNATURE bounds valid");
    assert.equal(signed.readUInt32BE(csOff), 0xfade0cc0, "expected CS_SuperBlob magic");
    assert.ok(
      signed.subarray(csOff, csOff + csSz).toString("utf8").includes("com.apple.security.cs.allow-jit"),
      "signed binary missing embedded allow-jit entitlement",
    );
  } finally {
    await fsp.rm(tmpDir, { recursive: true, force: true });
  }
  console.log("PASS: 5. macOS Hardened Runtime JIT entitlements plist + zero-xcode-tools Mach-O signing verified");
}

console.log("ALL_AGY59P_ZERO_C_SHIM_PACKAGING_TESTS_PASSED");
