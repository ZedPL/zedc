#!/usr/bin/env node
// Builds @zedpl/cli + 6 platform optionalDependency packages (@zedpl/cli-{linux,darwin,win32}-{x64,arm64})
// exposing zedc, zedc-cross, zedi, and zedsh native binaries plus lib/zed/backends/libzed_* dynlibs
// with zero runtime npm dependencies.
import fs from "node:fs";
import path from "node:path";

const rawArgs = process.argv.slice(2);
let requireRtShim = process.env.ZED_REQUIRE_RT_SHIM === "1";
let requireCross = process.env.ZED_REQUIRE_CROSS === "1";
let requireBackends = process.env.ZED_REQUIRE_BACKENDS === "1";
const positional = [];
for (const a of rawArgs) {
  if (a === "--require-rt-shim") requireRtShim = true;
  else if (a === "--require-cross") requireCross = true;
  else if (a === "--require-backends") requireBackends = true;
  else positional.push(a);
}
const [versionArg, binariesRoot, outDir] = positional;
if (!versionArg || !binariesRoot || !outDir) {
  console.error(
    "Usage: node packaging/npm/build_npm_packages.mjs <VERSION> <BINARIES_ROOT> <OUT_DIR> [--require-rt-shim] [--require-cross] [--require-backends]",
  );
  process.exit(2);
}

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

const version = versionArg.replace(/^v/, "");
const PLATFORMS = [
  { pkg: "@zedpl/cli-linux-x64", dir: "x86_64-linux", os: "linux", cpu: "x64", ext: "", dylibExt: ".so" },
  { pkg: "@zedpl/cli-linux-arm64", dir: "aarch64-linux", os: "linux", cpu: "arm64", ext: "", dylibExt: ".so" },
  { pkg: "@zedpl/cli-darwin-x64", dir: "x86_64-macos", os: "darwin", cpu: "x64", ext: "", dylibExt: ".dylib" },
  { pkg: "@zedpl/cli-darwin-arm64", dir: "aarch64-macos", os: "darwin", cpu: "arm64", ext: "", dylibExt: ".dylib" },
  { pkg: "@zedpl/cli-win32-x64", dir: "x86_64-windows", os: "win32", cpu: "x64", ext: ".exe", dylibExt: ".dll" },
  { pkg: "@zedpl/cli-win32-arm64", dir: "aarch64-windows", os: "win32", cpu: "arm64", ext: ".exe", dylibExt: ".dll" },
];

const optionalDependencies = {};

for (const p of PLATFORMS) {
  for (const badSub of ["lib", "lib64"]) {
    const srcBinLib = path.join(binariesRoot, p.dir, "bin", badSub);
    if (fs.existsSync(srcBinLib)) {
      console.error(`build_npm_packages: ERROR: forbidden bin/${badSub} directory present for ${p.pkg}: ${srcBinLib}`);
      process.exit(1);
    }
  }
  const pkgDir = path.join(outDir, p.pkg.replace("@zedpl/", "pkg-"));
  const binDir = path.join(pkgDir, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  for (const name of ["zedc", "zedi", "zedsh"]) {
    const src = path.join(binariesRoot, p.dir, "bin", `${name}${p.ext}`);
    const dst = path.join(binDir, `${name}${p.ext}`);
    fs.copyFileSync(src, dst);
    if (!p.ext) fs.chmodSync(dst, 0o755);
  }
  const crossSrc = path.join(binariesRoot, p.dir, "bin", `zedc-cross${p.ext}`);
  if (fs.existsSync(crossSrc)) {
    const crossDst = path.join(binDir, `zedc-cross${p.ext}`);
    fs.copyFileSync(crossSrc, crossDst);
    if (!p.ext) fs.chmodSync(crossDst, 0o755);
  } else if (requireCross) {
    console.error(`build_npm_packages: ERROR: missing bin/zedc-cross${p.ext} for ${p.pkg}: ${crossSrc}`);
    process.exit(1);
  }

  const rtObjSrc = path.join(binariesRoot, p.dir, "lib", "zed", "rt_shim.o");
  const rtCSrc = path.join(binariesRoot, p.dir, "share", "zed", "rt_shim.c");
  const hasRtObj = fs.existsSync(rtObjSrc) && fs.statSync(rtObjSrc).size > 0;
  const hasRtC = fs.existsSync(rtCSrc) && fs.statSync(rtCSrc).size > 0;
  if (requireRtShim || hasRtObj || hasRtC) {
    if (!hasRtObj) {
      console.error(`build_npm_packages: ERROR: missing lib/zed/rt_shim.o for ${p.pkg}: ${rtObjSrc}`);
      process.exit(1);
    }
    if (!hasRtC) {
      console.error(`build_npm_packages: ERROR: missing share/zed/rt_shim.c for ${p.pkg}: ${rtCSrc}`);
      process.exit(1);
    }
    const libZedDir = path.join(pkgDir, "lib", "zed");
    const shareZedDir = path.join(pkgDir, "share", "zed");
    fs.mkdirSync(libZedDir, { recursive: true });
    fs.mkdirSync(shareZedDir, { recursive: true });
    const rtObjDst = path.join(libZedDir, "rt_shim.o");
    const rtCDst = path.join(shareZedDir, "rt_shim.c");
    fs.copyFileSync(rtObjSrc, rtObjDst);
    fs.chmodSync(rtObjDst, 0o644);
    fs.copyFileSync(rtCSrc, rtCDst);
    fs.chmodSync(rtCDst, 0o644);
  }

  const backendsSrcDir = path.join(binariesRoot, p.dir, "lib", "zed", "backends");
  let backendEntries = [];
  if (fs.existsSync(backendsSrcDir) && fs.statSync(backendsSrcDir).isDirectory()) {
    backendEntries = fs
      .readdirSync(backendsSrcDir)
      .filter((name) => name.startsWith("libzed_"))
      .sort()
      .filter((name) => {
        const st = fs.lstatSync(path.join(backendsSrcDir, name));
        return st.isFile() || st.isSymbolicLink();
      });
  }
  if (requireBackends && backendEntries.length === 0) {
    console.error(`build_npm_packages: ERROR: missing lib/zed/backends/libzed_* for ${p.pkg}: ${backendsSrcDir}`);
    process.exit(1);
  }
  if (backendEntries.length > 0) {
    const backendsDstDir = path.join(pkgDir, "lib", "zed", "backends");
    fs.mkdirSync(backendsDstDir, { recursive: true });
    for (const name of backendEntries) {
      if (!name.endsWith(p.dylibExt)) {
        console.error(
          `build_npm_packages: ERROR: backend dynlib ${name} for ${p.pkg} must end with ${p.dylibExt}`,
        );
        process.exit(1);
      }
      const src = path.join(backendsSrcDir, name);
      const dst = path.join(backendsDstDir, name);
      const st = fs.lstatSync(src);
      if (st.isSymbolicLink()) {
        fs.symlinkSync(fs.readlinkSync(src), dst);
      } else {
        if (st.size <= 0) {
          console.error(`build_npm_packages: ERROR: empty backend dynlib for ${p.pkg}: ${src}`);
          process.exit(1);
        }
        fs.copyFileSync(src, dst);
        if (!p.ext) fs.chmodSync(dst, 0o755);
      }
    }
    if (requireBackends) {
      const stagedSet = new Set(backendEntries);
      for (const stem of CANONICAL_BACKEND_STEMS) {
        const expectedFile = `${stem}${p.dylibExt}`;
        if (!stagedSet.has(expectedFile)) {
          console.error(
            `build_npm_packages: ERROR: missing canonical backend dynlib ${expectedFile} for ${p.pkg} in ${backendsSrcDir}`,
          );
          process.exit(1);
        }
      }
    }
  }
  for (const badSub of ["lib", "lib64"]) {
    if (fs.existsSync(path.join(pkgDir, "bin", badSub))) {
      console.error(`build_npm_packages: ERROR: forbidden bin/${badSub} created in ${pkgDir}`);
      process.exit(1);
    }
  }

  const manifest = {
    name: p.pkg,
    version,
    description: `Native ZedPL binaries (zedc, zedc-cross, zedi, zedsh) and backend dynlibs for ${p.os}-${p.cpu}`,
    license: "MIT",
    homepage: "https://zedpl.org/",
    repository: { type: "git", url: "git+https://github.com/ZedPL/zedc.git" },
    os: [p.os],
    cpu: [p.cpu],
    files: ["bin/", "lib/", "share/"],
    publishConfig: { access: "public" },
  };
  fs.writeFileSync(path.join(pkgDir, "package.json"), JSON.stringify(manifest, null, 2) + "\n");
  optionalDependencies[p.pkg] = version;
}

const mainDir = path.join(outDir, "cli");
fs.mkdirSync(path.join(mainDir, "bin"), { recursive: true });

const launcherSource = `#!/usr/bin/env node
const { spawn } = require("node:child_process");
const path = require("node:path");
const tool = path.basename(process.argv[1]).replace(/\\.(js|cjs|cmd|ps1)$/i, "");
const key = \`\${process.platform}-\${process.arch}\`;
const pkg = \`@zedpl/cli-\${key}\`;
const ext = process.platform === "win32" ? ".exe" : "";
let binPath;
try {
  binPath = require.resolve(\`\${pkg}/bin/\${tool}\${ext}\`);
} catch (err) {
  console.error(\`zedpl: unsupported platform \${key} or missing optional package \${pkg}\`);
  process.exit(1);
}

// Ignore SIGINT in the launcher so Ctrl-C goes cleanly to the child (e.g. zedsh)
// without killing the launcher prematurely.
process.on("SIGINT", () => {});

const child = spawn(binPath, process.argv.slice(2), { stdio: "inherit" });

const forwardSignal = (sig) => {
  if (child.pid && child.exitCode === null && child.signalCode === null) {
    try {
      child.kill(sig);
    } catch (_) {}
  }
};
process.on("SIGTERM", () => forwardSignal("SIGTERM"));
process.on("SIGHUP", () => forwardSignal("SIGHUP"));

child.on("error", (err) => {
  console.error(err.message);
  process.exit(1);
});

child.on("exit", (code, signal) => {
  if (signal) {
    process.removeAllListeners("SIGINT");
    process.removeAllListeners("SIGTERM");
    process.removeAllListeners("SIGHUP");
    process.removeAllListeners(signal);
    try {
      process.kill(process.pid, signal);
    } catch (_) {
      process.exit(1);
    }
    return;
  }
  process.exit(code === null ? 1 : code);
});
`;

for (const name of ["zedc", "zedc-cross", "zedi", "zedsh"]) {
  const f = path.join(mainDir, "bin", `${name}.js`);
  fs.writeFileSync(f, launcherSource, { mode: 0o755 });
}

const cliReadme = `<p align="center">
  <img src="https://cdn.jsdelivr.net/gh/ZedPL/zedc@main/docs/assets/logo.png" alt="Zed Programming Language" width="180" />
</p>

# \`@zedpl/cli\` — Zed Programming Language Toolchain

Official native binary distribution of the **Zed** programming language toolchain:

- **\`zedc\`** — host-only static compiler, formatter, test/coverage runner, LSP server, and MCP server
- **\`zedc-cross\`** — cross-target compiler powered by orthogonal \`libzed_{be,os}_*\` backend dynlibs
- **\`zedi\`** — interactive interpreter/JIT script runner and REPL
- **\`zedsh\`** — interactive shell

## Install

\`\`\`bash
npm install -g @zedpl/cli
\`\`\`

## Links

- Website & Playground: https://zedpl.org/
- Source Repository: https://github.com/ZedPL/zedc
- Release Notes: https://github.com/ZedPL/zedc/releases/tag/v${version}
`;
fs.writeFileSync(path.join(mainDir, "README.md"), cliReadme, "utf8");

const mainPkg = {
  name: "@zedpl/cli",
  version,
  description: "Zed programming language toolchain: zedc, zedc-cross, zedi interpreter/JIT, zedsh shell",
  license: "MIT",
  homepage: "https://zedpl.org/",
  repository: { type: "git", url: "git+https://github.com/ZedPL/zedc.git" },
  bin: {
    zedc: "bin/zedc.js",
    "zedc-cross": "bin/zedc-cross.js",
    zedi: "bin/zedi.js",
    zedsh: "bin/zedsh.js",
  },
  files: ["bin/", "README.md"],
  optionalDependencies,
  publishConfig: { access: "public" },
};
fs.writeFileSync(path.join(mainDir, "package.json"), JSON.stringify(mainPkg, null, 2) + "\n");
console.log(`Built 7 npm packages for @zedpl/cli@${version} in ${outDir}`);
