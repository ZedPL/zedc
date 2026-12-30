"use strict";

const assert = require("assert");
const fs = require("fs");
const os = require("os");
const path = require("path");

const ext = require("../src/extension");

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "zed-vscode-bin-test-"));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

// 1. Default setting resolves bundled same-OS/arch bin/zedc on POSIX.
withTempDir((extDir) => {
  const binDir = path.join(extDir, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  const zedcBin = path.join(binDir, "zedc");
  fs.writeFileSync(zedcBin, "#!/bin/sh\nexit 0\n", { mode: 0o644 });

  const resolved = ext.resolveZedcBinaryPath("zedc", extDir, "linux");
  assert.strictEqual(resolved, zedcBin, "Default 'zedc' must resolve bundled bin/zedc");
  assert.strictEqual(ext.resolveZedcBinaryPath("", extDir, "linux"), zedcBin);
  // Ensure POSIX executable bit was restored.
  assert.ok((fs.statSync(zedcBin).mode & 0o111) !== 0, "Bundled POSIX zedc must be chmod +x");

  // Explicit user override must always take precedence over bundled binary.
  assert.strictEqual(
    ext.resolveZedcBinaryPath("/custom/bin/zedc", extDir, "linux"),
    "/custom/bin/zedc"
  );

  // Windows platform must look for bin/zedc.exe (NOT bin/zedc) and fall back cleanly when absent.
  assert.strictEqual(ext.resolveZedcBinaryPath("zedc", extDir, "win32"), "zedc");
});

// 2. Windows platform resolves bin/zedc.exe when bundled.
withTempDir((extDir) => {
  const binDir = path.join(extDir, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  const zedcExe = path.join(binDir, "zedc.exe");
  fs.writeFileSync(zedcExe, "MZ");

  assert.strictEqual(ext.resolveZedcBinaryPath("zedc", extDir, "win32"), zedcExe);
  assert.strictEqual(ext.resolveZedcBinaryPath("zedc.exe", extDir, "win32"), zedcExe);
  // POSIX platform must NOT accidentally pick up zedc.exe.
  assert.strictEqual(ext.resolveZedcBinaryPath("zedc", extDir, "darwin"), "zedc");
});

// 3. Universal VSIX (no bin/ directory) cleanly falls back to "zedc" on PATH.
withTempDir((extDir) => {
  assert.strictEqual(ext.resolveBundledZedcPath(extDir, "linux"), null);
  assert.strictEqual(ext.resolveZedcBinaryPath("zedc", extDir, "linux"), "zedc");
});

console.log("PASS: bundled_binary.test.js (bundled same-OS/arch zedc resolution + overrides + universal fallback)");
