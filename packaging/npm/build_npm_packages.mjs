#!/usr/bin/env node
// Builds @zedpl/cli + 6 platform optionalDependency packages (@zedpl/cli-{linux,darwin,win32}-{x64,arm64})
// exposing zedc, zedi, and zedsh native binaries with zero runtime npm dependencies.
import fs from "node:fs";
import path from "node:path";

const rawArgs = process.argv.slice(2);
let requireRtShim = process.env.ZED_REQUIRE_RT_SHIM === "1";
const positional = [];
for (const a of rawArgs) {
  if (a === "--require-rt-shim") requireRtShim = true;
  else positional.push(a);
}
const [versionArg, binariesRoot, outDir] = positional;
if (!versionArg || !binariesRoot || !outDir) {
  console.error(
    "Usage: node packaging/npm/build_npm_packages.mjs <VERSION> <BINARIES_ROOT> <OUT_DIR> [--require-rt-shim]",
  );
  process.exit(2);
}

const version = versionArg.replace(/^v/, "");
const PLATFORMS = [
  { pkg: "@zedpl/cli-linux-x64", dir: "x86_64-linux", os: "linux", cpu: "x64", ext: "" },
  { pkg: "@zedpl/cli-linux-arm64", dir: "aarch64-linux", os: "linux", cpu: "arm64", ext: "" },
  { pkg: "@zedpl/cli-darwin-x64", dir: "x86_64-macos", os: "darwin", cpu: "x64", ext: "" },
  { pkg: "@zedpl/cli-darwin-arm64", dir: "aarch64-macos", os: "darwin", cpu: "arm64", ext: "" },
  { pkg: "@zedpl/cli-win32-x64", dir: "x86_64-windows", os: "win32", cpu: "x64", ext: ".exe" },
  { pkg: "@zedpl/cli-win32-arm64", dir: "aarch64-windows", os: "win32", cpu: "arm64", ext: ".exe" },
];

const optionalDependencies = {};

for (const p of PLATFORMS) {
  const pkgDir = path.join(outDir, p.pkg.replace("@zedpl/", "pkg-"));
  const binDir = path.join(pkgDir, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  for (const name of ["zedc", "zedi", "zedsh"]) {
    const src = path.join(binariesRoot, p.dir, "bin", `${name}${p.ext}`);
    const dst = path.join(binDir, `${name}${p.ext}`);
    fs.copyFileSync(src, dst);
    if (!p.ext) fs.chmodSync(dst, 0o755);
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
  const manifest = {
    name: p.pkg,
    version,
    description: `Native ZedPL binaries (zedc, zedi, zedsh) for ${p.os}-${p.cpu}`,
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

for (const name of ["zedc", "zedi", "zedsh"]) {
  const f = path.join(mainDir, "bin", `${name}.js`);
  fs.writeFileSync(f, launcherSource, { mode: 0o755 });
}

const cliReadme = `<p align="center">
  <img src="https://cdn.jsdelivr.net/gh/ZedPL/zedc@main/docs/assets/logo.png" alt="Zed Programming Language" width="180" />
</p>

# \`@zedpl/cli\` — Zed Programming Language Toolchain

Official native binary distribution of the **Zed** programming language toolchain:

- **\`zedc\`** — compiler, formatter, test/coverage runner, LSP server, and MCP server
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
  description: "Zed programming language toolchain: zedc compiler, zedi interpreter/JIT, zedsh shell",
  license: "MIT",
  homepage: "https://zedpl.org/",
  repository: { type: "git", url: "git+https://github.com/ZedPL/zedc.git" },
  bin: {
    zedc: "bin/zedc.js",
    zedi: "bin/zedi.js",
    zedsh: "bin/zedsh.js",
  },
  files: ["bin/", "README.md"],
  optionalDependencies,
  publishConfig: { access: "public" },
};
fs.writeFileSync(path.join(mainDir, "package.json"), JSON.stringify(mainPkg, null, 2) + "\n");
console.log(`Built 7 npm packages for @zedpl/cli@${version} in ${outDir}`);
