#!/usr/bin/env node
// Standalone RED -> GREEN regression test for Codex PK1 remaining gap:
// `flake.nix` invokes `scripts/build_pure_zed_release.sh build-native --zero-c-shim`
// on both Linux and macOS, and `--zero-c-shim` unconditionally requires `python3`
// (for pure-RT archive & pre-compile/pre-link symbol audits). Therefore `pkgs.python3`
// must be in `zedpl`'s unconditional `nativeBuildInputs` (not Darwin-only).

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "../..");

const flake = fs.readFileSync(path.join(REPO_ROOT, "flake.nix"), "utf8");
const releaseScript = fs.readFileSync(
  path.join(REPO_ROOT, "scripts/build_pure_zed_release.sh"),
  "utf8",
);

// 1. Confirm scripts/build_pure_zed_release.sh --zero-c-shim genuinely requires python3 on Linux.
assert.match(
  releaseScript,
  /command -v python3 >\/dev\/null 2>&1 \|\| die "python3 is required to audit pure-Zed runtime archive"/,
  "expected pure-Zed runtime audit to require python3",
);
assert.match(
  releaseScript,
  /die "python3 is required for --zero-c-shim pre-compile symbol audit"/,
  "expected --zero-c-shim pre-compile audit to require python3",
);

// 2. Extract zedpl's nativeBuildInputs block from flake.nix.
const zedplIdx = flake.indexOf("zedpl = pkgs.stdenv.mkDerivation");
assert.ok(zedplIdx >= 0, "zedpl derivation must exist in flake.nix");
const zedplSlice = flake.slice(zedplIdx);
const nbiMatch = zedplSlice.match(/nativeBuildInputs\s*=\s*([\s\S]*?);/);
assert.ok(nbiMatch, "zedpl derivation must declare nativeBuildInputs");
const nbiExpr = nbiMatch[1];

// 3. Extract the unconditional base list `[ ... ]` before any `++ pkgs.lib.optionals`.
const baseListMatch = nbiExpr.match(/^\s*\[([^\]]*)\]/);
assert.ok(baseListMatch, "nativeBuildInputs must start with an unconditional list");
const baseInputs = baseListMatch[1].trim().split(/\s+/).filter(Boolean);

for (const req of ["pkgs.bash", "pkgs.clang", "pkgs.coreutils", "pkgs.python3"]) {
  assert.ok(
    baseInputs.includes(req),
    `PK1: ${req} missing from unconditional nativeBuildInputs: [${baseInputs.join(", ")}]`,
  );
}
assert.doesNotMatch(
  nbiExpr,
  /isDarwin\s*\[\s*pkgs\.python3\s*\]/,
  "PK1: pkgs.python3 must not be gated behind pkgs.stdenv.isDarwin",
);

// 4. Verify core PK1 pinned bootstrap & staged bin install invariants remain intact.
assert.match(flake, /pkgs\.fetchurl\s*\{/);
assert.match(flake, /autoPatchelfHook/);
assert.match(flake, /stage_bin="\$PWD\/dist\/stage\/zedpl-\$\{releaseTag\}-\$\{targetId\}\/bin"/);
assert.match(flake, /doInstallCheck\s*=\s*true;/);
assert.match(flake, /for tool in zedc zedc-cross zedi zedsh; do/);

console.log("PK1_FLAKE_NATIVE_INPUTS_RTG_OK");
