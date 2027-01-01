// Behavioral regression tests for PK1, PK2, PK3, D1, D2, D3, R5, R6, S4,
// and CLAUDE_AUDIT P4, P5, P9, P10, P11, P13, P14, P15.
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs/promises';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import { execFileSync, spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

function cleanChildEnv(overrides = {}) {
  const env = { ...process.env };
  for (const k of ['ZED_LIBZED_DIR', 'ZED_HOME', 'ZED_BIN_DIR', 'ZED_LIB_DIR', 'ZED_INSTALL_DIR', 'ZED_VERSION']) {
    delete env[k];
  }
  return { ...env, ...overrides };
}

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, { env: opts.env || cleanChildEnv(), stdio: ['ignore', 'pipe', 'pipe'] });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (d) => { stdout += d.toString(); });
    child.stderr.on('data', (d) => { stderr += d.toString(); });
    child.on('error', reject);
    child.on('close', (status, signal) => resolve({ status, signal, stdout, stderr }));
  });
}

const repoRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../../..');

function sha256Hex(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

async function withServer(handler, fn) {
  const server = http.createServer(handler);
  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
  const { port } = server.address();
  const baseUrl = `http://127.0.0.1:${port}`;
  try {
    return await fn(baseUrl);
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
}

// 1. PK1: flake.nix must pin per-host bootstrap hashes matching build_pure_zed_release.sh
//    and install from the staged bin directory (not dist/out/zedc).
{
  const flake = await fs.readFile(path.join(repoRoot, 'flake.nix'), 'utf8');
  const buildSh = await fs.readFile(path.join(repoRoot, 'scripts/build_pure_zed_release.sh'), 'utf8');
  const tagMatch = flake.match(/bootstrapTag\s*=\s*"([^"]+)"/);
  assert.ok(tagMatch, 'flake.nix must define bootstrapTag');
  const bootTagEsc = tagMatch[1].replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  for (const tgt of ['x86_64-linux', 'aarch64-linux', 'x86_64-macos', 'aarch64-macos']) {
    const m = buildSh.match(new RegExp(`${bootTagEsc}:${tgt}\\)\\s+echo "([0-9a-f]{64})"`));
    assert.ok(m, `missing pinned hash for ${tagMatch[1]}:${tgt} in build_pure_zed_release.sh`);
    assert.ok(flake.includes(m[1]), `flake.nix must pin ${tgt} bootstrap hash ${m[1]}`);
  }
  assert.ok(flake.includes('pkgs.fetchurl'), 'flake.nix must fetch pinned bootstrap via pkgs.fetchurl');
  assert.ok(flake.includes('--stage-dir'), 'flake.nix must pass --stage-dir to build_pure_zed_release.sh');
  assert.ok(!flake.includes('cp "$PWD/dist/out/zedc"'), 'flake.nix must not copy non-existent dist/out/zedc');
}

// 2. PK2: packaging/mise-asdf/bin/install must fail on curl/HTTP error, verify SHA-256,
//    and execute downloaded installer from temp file (no pipe-hiding).
{
  const installBin = path.join(repoRoot, 'packaging/mise-asdf/bin/install');
  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-pk2-'));
  try {
    const mockInstaller = [
      '#!/usr/bin/env sh',
      'set -eu',
      'mkdir -p "$ZED_INSTALL_DIR"',
      'printf "%s\\n" "$ZED_VERSION" > "$ZED_INSTALL_DIR/installed.txt"',
      'ver="${ZED_VERSION#v}"',
      'for b in zedc zedi zedsh; do',
      '  printf \'#!/usr/bin/env sh\\necho "%s %s"\\n\' "$b" "$ver" > "$ZED_INSTALL_DIR/$b"',
      '  chmod 0755 "$ZED_INSTALL_DIR/$b"',
      'done',
      '',
    ].join('\n');
    const mockSha = sha256Hex(Buffer.from(mockInstaller, 'utf8'));

    await withServer((req, res) => {
      if (req.url === '/ok.sh') {
        res.writeHead(200, { 'Content-Type': 'text/plain' });
        res.end(mockInstaller);
      } else {
        res.writeHead(404);
        res.end('not found');
      }
    }, async (baseUrl) => {
      // 404 must fail non-zero (no pipe hiding)
      const bad = await runCmd(installBin, [], {
        env: cleanChildEnv({
          ASDF_INSTALL_VERSION: '0.9.1',
          ASDF_INSTALL_PATH: path.join(tmpDir, 'bad'),
          ZED_INSTALLER_URL: `${baseUrl}/missing.sh`,
        }),
        encoding: 'utf8',
      });
      assert.notEqual(bad.status, 0, 'mise install must fail on HTTP 404');

      // Wrong SHA-256 must fail before execution
      const badSha = await runCmd(installBin, [], {
        env: cleanChildEnv({
          ASDF_INSTALL_VERSION: '0.9.1',
          ASDF_INSTALL_PATH: path.join(tmpDir, 'badsha'),
          ZED_INSTALLER_URL: `${baseUrl}/ok.sh`,
          ZED_INSTALLER_SHA256: '0'.repeat(64),
        }),
        encoding: 'utf8',
      });
      assert.notEqual(badSha.status, 0, 'mise install must fail on SHA-256 mismatch');

      // Valid download + SHA-256 succeeds
      const okPath = path.join(tmpDir, 'ok');
      const ok = await runCmd(installBin, [], {
        env: cleanChildEnv({
          ASDF_INSTALL_VERSION: '0.9.1',
          ASDF_INSTALL_PATH: okPath,
          ZED_INSTALLER_URL: `${baseUrl}/ok.sh`,
          ZED_INSTALLER_SHA256: mockSha,
        }),
        encoding: 'utf8',
      });
      assert.equal(ok.status, 0, `mise install failed: ${ok.stderr}`);
      const recorded = (await fs.readFile(path.join(okPath, 'bin/installed.txt'), 'utf8')).trim();
      assert.equal(recorded, 'v0.9.1');
    });
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 3. R6: packaging/mise-asdf/bin/list-all must paginate JSON cleanly and fail on HTTP error.
{
  const listAllBin = path.join(repoRoot, 'packaging/mise-asdf/bin/list-all');
  await withServer((req, res) => {
    const u = new URL(req.url, 'http://127.0.0.1');
    if (u.pathname === '/fail') {
      res.writeHead(500);
      res.end('server error');
      return;
    }
    const page = Number(u.searchParams.get('page') || '1');
    res.writeHead(200, { 'Content-Type': 'application/json' });
    if (page === 1) {
      res.end(JSON.stringify([
        { tag_name: 'v0.9.1', draft: false },
        { tag_name: 'v0.10.0', draft: true },
      ]));
    } else if (page === 2) {
      res.end(JSON.stringify([
        { tag_name: 'v0.8.0', draft: false },
      ]));
    } else {
      res.end('[]');
    }
  }, async (baseUrl) => {
    const ok = await runCmd(listAllBin, [], {
      env: {
        ...process.env,
        ZED_RELEASES_API_URL: `${baseUrl}/releases`,
        ZED_RELEASES_PER_PAGE: '2',
      },
      encoding: 'utf8',
    });
    assert.equal(ok.status, 0, `list-all failed: ${ok.stderr}`);
    assert.deepEqual(ok.stdout.trim().split('\n'), ['0.8.0', '0.9.1']);

    const fail = await runCmd(listAllBin, [], {
      env: { ...process.env, ZED_RELEASES_API_URL: `${baseUrl}/fail` },
      encoding: 'utf8',
    });
    assert.notEqual(fail.status, 0, 'list-all must fail on HTTP 500');
  });
}

// 4. PK3/S4: packaging/install.{sh,ps1} == docs/site/install.{sh,ps1}, verify all 3 binaries
//    with --version BEFORE switching active path atomically.
{
  const pkgSh = await fs.readFile(path.join(repoRoot, 'packaging/install.sh'));
  const siteSh = await fs.readFile(path.join(repoRoot, 'docs/site/install.sh'));
  assert.equal(Buffer.compare(pkgSh, siteSh), 0, 'install.sh must be byte-identical');

  const pkgPs1 = await fs.readFile(path.join(repoRoot, 'packaging/install.ps1'), 'utf8');
  const sitePs1 = await fs.readFile(path.join(repoRoot, 'docs/site/install.ps1'), 'utf8');
  assert.equal(pkgPs1, sitePs1, 'install.ps1 must be byte-identical');
  assert.ok(pkgPs1.includes('$StageDir') && (pkgPs1.includes('$LASTEXITCODE -ne 0') || (pkgPs1.includes('$ExitCode = $LASTEXITCODE') && pkgPs1.includes('$ExitCode -ne 0'))), 'install.ps1 must verify all 3 binaries in StageDir');

  // P13 & P15: PowerShell PATH update must split on ';', trim trailing slashes, avoid substring
  // -notlike matching, normalize missing leading 'v', check --version exit code, use
  // CreateSubKey("Environment"), read unexpanded PATH via DoNotExpandEnvironmentNames, compare
  // entries after ExpandEnvironmentVariables, preserve REG_EXPAND_SZ via
  // $EnvKey.SetValue("Path", ..., $WriteKind) (NEVER SetEnvironmentVariable("Path", ...)),
  // and broadcast via a transient dummy User env var.
  assert.ok(!pkgPs1.includes('-notlike "*$InstallDir*"'), 'P13: install.ps1 must not use substring -notlike PATH check');
  assert.ok(pkgPs1.includes("-split ';'"), 'P13: install.ps1 must split PATH on semicolon');
  assert.ok(pkgPs1.includes("TrimEnd('\\')"), 'P13: install.ps1 must trim trailing slashes when normalizing PATH entries');
  assert.ok(pkgPs1.includes('$Version.StartsWith("v")'), 'P13: install.ps1 must normalize missing leading v in ZED_VERSION');
  assert.ok(pkgPs1.includes('CreateSubKey("Environment")'), 'P15: install.ps1 must use CreateSubKey("Environment")');
  assert.ok(!pkgPs1.includes('OpenSubKey("Environment"'), 'P15: install.ps1 must not use OpenSubKey("Environment")');
  assert.ok(pkgPs1.includes('DoNotExpandEnvironmentNames'), 'P15: install.ps1 must read PATH with DoNotExpandEnvironmentNames');
  assert.ok(pkgPs1.includes('ExpandEnvironmentVariables'), 'P15: install.ps1 must compare expanded PATH entries');
  assert.ok(
    pkgPs1.includes('$EnvKey.SetValue("Path", $NewPath, $WriteKind)') &&
      pkgPs1.includes('[Microsoft.Win32.RegistryValueKind]::ExpandString'),
    'P15: install.ps1 must preserve REG_EXPAND_SZ when writing Path',
  );
  assert.ok(
    !/SetEnvironmentVariable\(\s*"Path"/i.test(pkgPs1),
    'P15: install.ps1 must NEVER write Path via SetEnvironmentVariable (downgrades REG_EXPAND_SZ to REG_SZ)',
  );
  assert.ok(
    pkgPs1.includes('ZEDPL_ENV_NOTIFY_') &&
      pkgPs1.includes('[Environment]::SetEnvironmentVariable($NotifyVar, $null, "User")'),
    'P15: install.ps1 must broadcast WM_SETTINGCHANGE via transient dummy variable',
  );

  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-pk3-'));
  try {
    const osName = process.platform === 'darwin' ? 'macos' : 'linux';
    const archName = process.arch === 'arm64' ? 'aarch64' : 'x86_64';
    const target = `${archName}-${osName}`;
    const ver = 'v0.9.1';
    const archiveName = `zedpl-${ver}-${target}.tar.xz`;

    async function makeArchive(subName, binScripts) {
      const root = path.join(tmpDir, subName);
      const binDir = path.join(root, `zedpl-${ver}-${target}/bin`);
      await fs.mkdir(binDir, { recursive: true });
      for (const [name, content] of Object.entries(binScripts)) {
        const p = path.join(binDir, name);
        await fs.writeFile(p, content, { mode: 0o755 });
      }
      const outArc = path.join(tmpDir, `${subName}.tar.xz`);
      execFileSync('tar', ['-cJf', outArc, '-C', root, `zedpl-${ver}-${target}`]);
      return fs.readFile(outArc);
    }

    const goodArc = await makeArchive('good', {
      zedc: '#!/usr/bin/env sh\necho "zedc 0.9.1"\n',
      zedi: '#!/usr/bin/env sh\necho "zedi 0.9.1"\n',
      zedsh: '#!/usr/bin/env sh\necho "zedsh 0.9.1"\n',
    });
    const brokenZedshArc = await makeArchive('broken_zedsh', {
      zedc: '#!/usr/bin/env sh\necho "zedc 0.9.2"\n',
      zedi: '#!/usr/bin/env sh\necho "zedi 0.9.2"\n',
      zedsh: '#!/usr/bin/env sh\nexit 42\n',
    });

    const installDir = path.join(tmpDir, 'active_bin');
    const installer = path.join(repoRoot, 'packaging/install.sh');

    await withServer((req, res) => {
      if (req.url === `/good/${archiveName}`) {
        res.writeHead(200);
        res.end(goodArc);
      } else if (req.url === '/good/SHA256SUMS.txt') {
        res.writeHead(200);
        res.end(`${sha256Hex(goodArc)}  ${archiveName}\n`);
      } else if (req.url === `/broken/${archiveName}`) {
        res.writeHead(200);
        res.end(brokenZedshArc);
      } else if (req.url === '/broken/SHA256SUMS.txt') {
        res.writeHead(200);
        res.end(`${sha256Hex(brokenZedshArc)}  ${archiveName}\n`);
      } else {
        res.writeHead(404);
        res.end('not found');
      }
    }, async (baseUrl) => {
      // Good install succeeds and installs all 3
      const r1 = await runCmd(installer, [], {
        env: cleanChildEnv({ HOME: tmpDir, ZED_VERSION: ver, ZED_INSTALL_DIR: installDir, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good` }),
        encoding: 'utf8',
      });
      assert.equal(r1.status, 0, `install.sh failed on good archive: ${r1.stderr}`);
      assert.equal(execFileSync(path.join(installDir, 'zedc'), ['--version'], { encoding: 'utf8' }).trim(), 'zedc 0.9.1');
      assert.equal(execFileSync(path.join(installDir, 'zedsh'), ['--version'], { encoding: 'utf8' }).trim(), 'zedsh 0.9.1');

      // Broken zedsh --version must FAIL and leave active_bin at 0.9.1 untouched!
      const r2 = await runCmd(installer, [], {
        env: cleanChildEnv({ HOME: tmpDir, ZED_VERSION: ver, ZED_INSTALL_DIR: installDir, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/broken` }),
        encoding: 'utf8',
      });
      assert.notEqual(r2.status, 0, 'install.sh must fail when zedsh --version fails');
      assert.equal(
        execFileSync(path.join(installDir, 'zedc'), ['--version'], { encoding: 'utf8' }).trim(),
        'zedc 0.9.1',
        'active zedc must remain untouched when staged verification fails',
      );
    });
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 5. D1 & D2: update_docs_site_release.sh must use valid wasm32-standalone target,
//    reject incomplete candidate WASM before promoting, build API docs in temp dir,
//    validate indexes + relative links before atomic swap, and leave existing
//    docs/site/api and zed_playground.wasm untouched on any failure.
{
  const updateScriptPath = path.join(repoRoot, 'scripts/update_docs_site_release.sh');
  const updateScriptSrc = await fs.readFile(updateScriptPath, 'utf8');
  assert.ok(
    !updateScriptSrc.includes('wasm32-unknown-unknown'),
    'D2: update_docs_site_release.sh must not use stale wasm32-unknown-unknown target',
  );
  assert.ok(
    updateScriptSrc.includes('--target wasm32-standalone'),
    'D2: update_docs_site_release.sh must target wasm32-standalone',
  );
  assert.ok(
    updateScriptSrc.includes('validatePlaygroundWasmArtifact'),
    'D1: update_docs_site_release.sh must invoke shared validatePlaygroundWasmArtifact validator',
  );

  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-d1-d2-'));
  try {
    const realWasmPath = path.join(repoRoot, 'docs/site/wasm/zed_playground.wasm');
    const realWasmBefore = await fs.readFile(realWasmPath);
    const apiIndexPath = path.join(repoRoot, 'docs/site/api/index.html');
    const apiIndexBefore = await fs.readFile(apiIndexPath, 'utf8');

    // D1 negative: candidate missing format_zed must fail before promoting zed_playground.wasm.
    const sec = (id, payload) => [id, payload.length, ...payload];
    const str = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
    const badWasmBytes = new Uint8Array([
      0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
      ...sec(1, [3, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 2, 0x7f, 0x7f, 0, 0x60, 2, 0x7f, 0x7f, 1, 0x7e]),
      ...sec(3, [4, 0, 1, 2, 2]),
      ...sec(5, [1, 0, 1]),
      ...sec(7, [
        5,
        ...str('memory'), 0x02, 0,
        ...str('alloc'), 0x00, 0,
        ...str('dealloc'), 0x00, 1,
        ...str('eval_zed'), 0x00, 2,
        ...str('check_zed'), 0x00, 3,
      ]),
      ...sec(10, [4, 4, 0, 0x41, 0, 0x0b, 2, 0, 0x0b, 4, 0, 0x42, 0, 0x0b, 4, 0, 0x42, 0, 0x0b]),
    ]);
    const badWasmPath = path.join(tmpDir, 'bad_missing_format.wasm');
    await fs.writeFile(badWasmPath, badWasmBytes);
    const badWasmRes = await runCmd(
      updateScriptPath,
      ['--tag', 'v0.9.1', '--playground-wasm', badWasmPath, '--skip-npm-test'],
      { encoding: 'utf8' },
    );
    assert.notEqual(badWasmRes.status, 0, 'D1: update_docs_site_release.sh must reject incomplete candidate WASM');
    const realWasmAfter = await fs.readFile(realWasmPath);
    assert.equal(Buffer.compare(realWasmAfter, realWasmBefore), 0, 'D1: existing zed_playground.wasm must remain untouched');

    // D2a: Fails on second zedc doc invocation (stdlib) after creating staged prelude/index.html.
    const logPath = path.join(tmpDir, 'zedc_invocations.log');
    const fakeZedc = path.join(tmpDir, 'fake_zedc');
    await fs.writeFile(
      fakeZedc,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        `printf '%s\\n' "$*" >> "${logPath}"`,
        'out=""',
        'prev=""',
        'for a in "$@"; do',
        '  if [ "$prev" = "--out" ]; then out="$a"; fi',
        '  prev="$a"',
        'done',
        'case "$out" in',
        '  */prelude) mkdir -p "$out"; printf "<html><body>ok</body></html>\\n" > "$out/index.html" ;;',
        '  *) exit 1 ;;',
        'esac',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const resFail = await runCmd(
      updateScriptPath,
      ['--tag', 'v0.9.1', '--playground-wasm', realWasmPath, '--zedc-bin', fakeZedc, '--skip-npm-test'],
      { encoding: 'utf8' },
    );
    assert.notEqual(resFail.status, 0, 'D2a: update_docs_site_release.sh must fail when zedc doc fails');
    const calls = (await fs.readFile(logPath, 'utf8')).trim().split('\n');
    assert.ok(calls.some((c) => c.includes('/prelude')), 'D2a: prelude doc generation must have executed');
    assert.ok(calls.some((c) => c.includes('/stdlib')), 'D2a: stdlib doc generation must have executed and failed');
    const apiIndexAfterFail = await fs.readFile(apiIndexPath, 'utf8');
    assert.equal(apiIndexAfterFail, apiIndexBefore, 'D2a: existing docs/site/api/index.html must remain untouched on failure');

    // D2b: Both prelude and stdlib succeed, but stdlib/index.html has a broken relative link;
    //      pre-swap validator MUST reject it and leave existing docs/site/api untouched!
    const fakeBrokenLinkZedc = path.join(tmpDir, 'fake_broken_link_zedc');
    await fs.writeFile(
      fakeBrokenLinkZedc,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'out=""',
        'prev=""',
        'for a in "$@"; do',
        '  if [ "$prev" = "--out" ]; then out="$a"; fi',
        '  prev="$a"',
        'done',
        'mkdir -p "$out"',
        'case "$out" in',
        '  */prelude) printf "<html><body><a href=\\"../index.html\\">Home</a></body></html>\\n" > "$out/index.html" ;;',
        '  */stdlib)  printf "<html><body><a href=\\"./does_not_exist.html\\">Broken</a></body></html>\\n" > "$out/index.html" ;;',
        '  *)         printf "<html><body>ok</body></html>\\n" > "$out/index.html" ;;',
        'esac',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const resBrokenLink = await runCmd(
      updateScriptPath,
      ['--tag', 'v0.9.1', '--playground-wasm', realWasmPath, '--zedc-bin', fakeBrokenLinkZedc, '--skip-npm-test'],
      { encoding: 'utf8' },
    );
    assert.notEqual(resBrokenLink.status, 0, 'D2b: pre-swap link validator must reject broken relative href');
    assert.ok(
      resBrokenLink.stderr.includes('broken relative link') || resBrokenLink.stderr.includes('failed index/link validation'),
      `D2b: expected broken link diagnostic, got: ${resBrokenLink.stderr}`,
    );
    const apiIndexAfterLinkFail = await fs.readFile(apiIndexPath, 'utf8');
    assert.equal(apiIndexAfterLinkFail, apiIndexBefore, 'D2b: existing docs/site/api must survive broken-link validation failure');

    // Confirm no leftover temporary .api-stage.* directories remain in docs/site
    const siteEntries = await fs.readdir(path.join(repoRoot, 'docs/site'));
    assert.ok(!siteEntries.some((e) => e.startsWith('.api-stage.')), 'D2: temporary .api-stage.* directory must be cleaned up');
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 6. P4: PyPI Linux wheels use manylinux_2_34 (not manylinux_2_17/manylinux2014),
//    verify_wheels.mjs enforces PEP 427 + ELF arch + required GLIBC <= 2.34,
//    release.yml invokes verify_wheels.mjs, and INSTALL.md documents glibc 2.34.
{
  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-p4-site-'));
  try {
    function makeElfStub(eMachine) {
      const b = Buffer.alloc(64, 0);
      b[0] = 0x7f; b[1] = 0x45; b[2] = 0x4c; b[3] = 0x46; // \x7fELF
      b[4] = 2; // 64-bit
      b[5] = 1; // little-endian
      b[6] = 1; // EV_CURRENT
      b.writeUInt16LE(2, 16); // ET_EXEC
      b.writeUInt16LE(eMachine, 18);
      return b;
    }

    const binariesRoot = path.join(tmpDir, 'extracted');
    const targets = [
      { dir: 'x86_64-linux', ext: '', data: makeElfStub(0x3e) },
      { dir: 'aarch64-linux', ext: '', data: makeElfStub(0xb7) },
      { dir: 'x86_64-macos', ext: '', data: Buffer.from('mock-macos-x64') },
      { dir: 'aarch64-macos', ext: '', data: Buffer.from('mock-macos-arm64') },
      { dir: 'x86_64-windows', ext: '.exe', data: Buffer.from('MZ-win-x64') },
      { dir: 'aarch64-windows', ext: '.exe', data: Buffer.from('MZ-win-arm64') },
    ];
    for (const t of targets) {
      const binDir = path.join(binariesRoot, t.dir, 'bin');
      const rtDir = path.join(binariesRoot, t.dir, 'lib', 'zed', 'rt');
      await fs.mkdir(binDir, { recursive: true });
      await fs.mkdir(rtDir, { recursive: true });
      for (const bin of ['zedc', 'zedi', 'zedsh']) {
        await fs.writeFile(path.join(binDir, `${bin}${t.ext}`), t.data, { mode: 0o755 });
      }
      await fs.writeFile(path.join(rtDir, 'libzed_rt_pure.a'), Buffer.from('!<arch>\nmock-pure-rt'));
      await fs.writeFile(path.join(rtDir, 'zed_start.o'), t.data);
    }

    const outPypi = path.join(tmpDir, 'dist-pypi');
    const buildRes = await runCmd('node', [path.join(repoRoot, 'packaging/pypi/build_wheels.mjs'), 'v0.9.1', binariesRoot, outPypi]);
    assert.equal(buildRes.status, 0, `P4: build_wheels.mjs failed: ${buildRes.stderr}`);

    const wheels = (await fs.readdir(outPypi)).sort();
    assert.ok(wheels.includes('zedpl-0.9.1-py3-none-manylinux_2_34_x86_64.whl'), 'P4: missing manylinux_2_34_x86_64 wheel');
    assert.ok(wheels.includes('zedpl-0.9.1-py3-none-manylinux_2_34_aarch64.whl'), 'P4: missing manylinux_2_34_aarch64 wheel');
    assert.ok(!wheels.some((w) => w.includes('manylinux_2_17') || w.includes('manylinux2014')), 'P4: legacy manylinux_2_17/2014 wheel forbidden');

    // Mock readelf reporting GLIBC_2.34 (and WEAK GLIBC_2.39) -> MUST PASS --require-elf
    const mockOkBin = path.join(tmpDir, 'mock_readelf_ok');
    await fs.mkdir(mockOkBin, { recursive: true });
    await fs.writeFile(
      path.join(mockOkBin, 'readelf'),
      [
        '#!/usr/bin/env sh',
        'cat <<EOF',
        "Version needs section '.gnu.version_r' contains 1 entry:",
        '  000000: Version: 1  File: libc.so.6  Cnt: 4',
        '  0x0010:   Name: GLIBC_2.2.5  Flags: none  Version: 2',
        '  0x0020:   Name: GLIBC_2.33  Flags: none  Version: 3',
        '  0x0030:   Name: GLIBC_2.34  Flags: none  Version: 4',
        '  0x0040:   Name: GLIBC_2.39  Flags: WEAK  Version: 5',
        'EOF',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const verifyOk = await runCmd(
      'node',
      [path.join(repoRoot, 'packaging/pypi/verify_wheels.mjs'), 'v0.9.1', outPypi, '--require-elf'],
      { env: { ...process.env, PATH: `${mockOkBin}:${process.env.PATH}` } },
    );
    assert.equal(verifyOk.status, 0, `P4: verify_wheels.mjs should pass for GLIBC_2.34: ${verifyOk.stderr}`);
    assert.ok(verifyOk.stdout.includes('max_glibc=GLIBC_2.34'), `P4: expected max_glibc=GLIBC_2.34, got: ${verifyOk.stdout}`);

    // Mock readelf reporting required GLIBC_2.38 (Flags: none) -> MUST FAIL CLOSED!
    const mockBadBin = path.join(tmpDir, 'mock_readelf_bad');
    await fs.mkdir(mockBadBin, { recursive: true });
    await fs.writeFile(
      path.join(mockBadBin, 'readelf'),
      [
        '#!/usr/bin/env sh',
        'cat <<EOF',
        "Version needs section '.gnu.version_r' contains 1 entry:",
        '  000000: Version: 1  File: libc.so.6  Cnt: 2',
        '  0x0010:   Name: GLIBC_2.34  Flags: none  Version: 2',
        '  0x0020:   Name: GLIBC_2.38  Flags: none  Version: 3',
        'EOF',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const verifyBad = await runCmd(
      'node',
      [path.join(repoRoot, 'packaging/pypi/verify_wheels.mjs'), 'v0.9.1', outPypi, '--require-elf'],
      { env: { ...process.env, PATH: `${mockBadBin}:${process.env.PATH}` } },
    );
    assert.notEqual(verifyBad.status, 0, 'P4: verify_wheels.mjs must fail closed when required GLIBC exceeds 2.34');
    assert.ok(verifyBad.stderr.includes('GLIBC_2.38'), `P4: expected GLIBC_2.38 diagnostic, got: ${verifyBad.stderr}`);

    // Legacy manylinux_2_17 wheel file present -> MUST FAIL CLOSED!
    const legacyWhl = path.join(outPypi, 'zedpl-0.9.1-py3-none-manylinux_2_17_x86_64.whl');
    await fs.writeFile(legacyWhl, 'dummy');
    const verifyLegacy = await runCmd(
      'node',
      [path.join(repoRoot, 'packaging/pypi/verify_wheels.mjs'), 'v0.9.1', outPypi],
    );
    assert.notEqual(verifyLegacy.status, 0, 'P4: verify_wheels.mjs must reject manylinux_2_17 wheel');
    await fs.rm(legacyWhl);

    const releaseYml = await fs.readFile(path.join(repoRoot, '.github/workflows/release.yml'), 'utf8');
    assert.ok(
      releaseYml.includes('node packaging/pypi/verify_wheels.mjs "$TAG_NAME" dist-pypi --require-elf'),
      'P4: release.yml must verify built PyPI wheel glibc tags via verify_wheels.mjs --require-elf',
    );
    const installMd = await fs.readFile(path.join(repoRoot, 'INSTALL.md'), 'utf8');
    assert.ok(installMd.includes('glibc 2.34') && installMd.includes('manylinux_2_34'), 'P4: INSTALL.md must document glibc 2.34 / manylinux_2_34');
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 7. P5: npm CLI launcher uses spawn (not spawnSync), ignores SIGINT while child runs,
//    forwards SIGTERM & SIGHUP, re-raises terminating signal, and propagates exit code.
{
  const buildNpmSrc = await fs.readFile(path.join(repoRoot, 'packaging/npm/build_npm_packages.mjs'), 'utf8');
  assert.ok(!buildNpmSrc.includes('spawnSync'), 'P5: npm launcher must not use spawnSync');
  assert.ok(buildNpmSrc.includes('const { spawn } = require("node:child_process")'), 'P5: npm launcher must use spawn');

  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-p5-site-'));
  try {
    const binariesRoot = path.join(tmpDir, 'extracted');
    for (const p of [
      { dir: 'x86_64-linux', ext: '' },
      { dir: 'aarch64-linux', ext: '' },
      { dir: 'x86_64-macos', ext: '' },
      { dir: 'aarch64-macos', ext: '' },
      { dir: 'x86_64-windows', ext: '.exe' },
      { dir: 'aarch64-windows', ext: '.exe' },
    ]) {
      const binDir = path.join(binariesRoot, p.dir, 'bin');
      await fs.mkdir(binDir, { recursive: true });
      for (const name of ['zedc', 'zedi', 'zedsh']) {
        await fs.writeFile(path.join(binDir, `${name}${p.ext}`), p.ext ? 'MZ' : `#!/usr/bin/env sh\necho "${name} 0.9.1"\n`, { mode: 0o755 });
      }
    }

    const outNpm = path.join(tmpDir, 'dist-npm');
    const rBuild = await runCmd('node', [path.join(repoRoot, 'packaging/npm/build_npm_packages.mjs'), 'v0.9.1', binariesRoot, outNpm]);
    assert.equal(rBuild.status, 0, `P5: build_npm_packages.mjs failed: ${rBuild.stderr}`);

    // Stage @zedpl/cli and host platform package into a local node_modules tree (offline, zero network)
    const hostKey = `${process.platform}-${process.arch}`;
    const hostPkgDir = path.join(outNpm, `pkg-cli-${hostKey}`);
    const runRoot = path.join(tmpDir, 'run');
    const nmScope = path.join(runRoot, 'node_modules/@zedpl');
    await fs.mkdir(nmScope, { recursive: true });
    await fs.cp(hostPkgDir, path.join(nmScope, `cli-${hostKey}`), { recursive: true });
    await fs.cp(path.join(outNpm, 'cli'), path.join(nmScope, 'cli'), { recursive: true });

    const launcherPath = path.join(nmScope, 'cli/bin/zedsh.js');
    const childBinPath = path.join(nmScope, `cli-${hostKey}/bin/zedsh`);

    // P5a: SIGINT sent to process group while child traps SIGINT -> launcher survives & exits 0!
    await fs.writeFile(
      childBinPath,
      [
        '#!/usr/bin/env bash',
        'caught=0',
        "trap 'caught=1; echo CAUGHT_SIGINT' INT",
        'echo READY',
        'for i in $(seq 1 80); do',
        '  if [ "$caught" -eq 1 ]; then break; fi',
        '  sleep 0.05',
        'done',
        'if [ "$caught" -eq 1 ]; then exit 0; else exit 99; fi',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const sigintCatch = await new Promise((resolve, reject) => {
      const child = spawn(process.execPath, [launcherPath], {
        detached: true,
        stdio: ['ignore', 'pipe', 'pipe'],
      });
      let stdout = '';
      let stderr = '';
      let sent = false;
      child.stdout.on('data', (d) => {
        stdout += d.toString();
        if (!sent && stdout.includes('READY')) {
          sent = true;
          process.kill(-child.pid, 'SIGINT');
        }
      });
      child.stderr.on('data', (d) => { stderr += d.toString(); });
      child.on('error', reject);
      child.on('close', (code, signal) => resolve({ code, signal, stdout, stderr }));
    });
    assert.equal(sigintCatch.code, 0, `P5a: launcher must survive process-group SIGINT when child catches it; got ${JSON.stringify(sigintCatch)}`);
    assert.ok(sigintCatch.stdout.includes('CAUGHT_SIGINT'), `P5a: child must catch SIGINT; stdout=${sigintCatch.stdout}`);

    // P5b: SIGINT kills child that does not trap SIGINT -> launcher re-raises SIGINT!
    await fs.writeFile(childBinPath, '#!/usr/bin/env bash\necho READY\nsleep 10\n', { mode: 0o755 });
    const sigintDie = await new Promise((resolve, reject) => {
      const child = spawn(process.execPath, [launcherPath], {
        detached: true,
        stdio: ['ignore', 'pipe', 'pipe'],
      });
      let stdout = '';
      let sent = false;
      child.stdout.on('data', (d) => {
        stdout += d.toString();
        if (!sent && stdout.includes('READY')) {
          sent = true;
          process.kill(-child.pid, 'SIGINT');
        }
      });
      child.on('error', reject);
      child.on('close', (code, signal) => resolve({ code, signal }));
    });
    assert.equal(sigintDie.signal, 'SIGINT', `P5b: launcher must re-raise SIGINT when child dies from SIGINT; got ${JSON.stringify(sigintDie)}`);

    // P5c: SIGTERM & SIGHUP forwarded to child and re-raised by launcher!
    for (const sig of ['SIGTERM', 'SIGHUP']) {
      const res = await new Promise((resolve, reject) => {
        const child = spawn(process.execPath, [launcherPath], { stdio: ['ignore', 'pipe', 'pipe'] });
        let stdout = '';
        let sent = false;
        child.stdout.on('data', (d) => {
          stdout += d.toString();
          if (!sent && stdout.includes('READY')) {
            sent = true;
            child.kill(sig);
          }
        });
        child.on('error', reject);
        child.on('close', (code, signal) => resolve({ code, signal }));
      });
      assert.equal(res.signal, sig, `P5c: launcher must forward and re-raise ${sig}; got ${JSON.stringify(res)}`);
    }

    // P5d: Child exit code propagation
    await fs.writeFile(childBinPath, '#!/usr/bin/env sh\nexit 37\n', { mode: 0o755 });
    const exitRes = await runCmd(process.execPath, [launcherPath]);
    assert.equal(exitRes.status, 37, 'P5d: launcher must exit with child exit code 37');
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 8. P9: Idempotent npm & PyPI publish (skip already-published npm versions via npm view,
//    do not falsely skip on empty stdout, and pass skip-existing: true to PyPI publish).
{
  const releaseYml = await fs.readFile(path.join(repoRoot, '.github/workflows/release.yml'), 'utf8');
  const singleYml = await fs.readFile(path.join(repoRoot, '.github/workflows/publish-single-channel.yml'), 'utf8');
  assert.ok(releaseYml.includes('packaging/npm/publish_npm_tarballs.sh'), 'P9: release.yml must use idempotent publish_npm_tarballs.sh');
  assert.ok(singleYml.includes('packaging/npm/publish_npm_tarballs.sh'), 'P9: publish-single-channel.yml must use idempotent publish_npm_tarballs.sh');
  assert.ok(releaseYml.includes('skip-existing: true'), 'P9: release.yml PyPI publish must set skip-existing: true');

  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-p9-site-'));
  try {
    const tgzRoot = path.join(tmpDir, 'tarballs');
    await fs.mkdir(path.join(tgzRoot, 'platforms'), { recursive: true });
    await fs.mkdir(path.join(tgzRoot, 'cli'), { recursive: true });

    async function makePkgTgz(subDir, fileName, pkgName, ver, extraFields = {}) {
      const stage = path.join(tmpDir, 'pkg_stage', fileName);
      await fs.mkdir(path.join(stage, 'package'), { recursive: true });
      await fs.writeFile(
        path.join(stage, 'package/package.json'),
        JSON.stringify({ name: pkgName, version: ver, ...extraFields }) + '\n',
      );
      execFileSync('tar', ['-czf', path.join(tgzRoot, subDir, fileName), '-C', stage, 'package']);
    }
    await makePkgTgz('platforms', 'a-linux-x64.tgz', '@zedpl/cli-linux-x64', '0.9.1');
    await makePkgTgz('platforms', 'b-linux-arm64.tgz', '@zedpl/cli-linux-arm64', '0.9.1');
    await makePkgTgz('platforms', 'c-darwin-x64.tgz', '@zedpl/cli-darwin-x64', '0.9.1');
    await makePkgTgz('cli', 'cli.tgz', '@zedpl/cli', '0.9.1', {
      optionalDependencies: {
        '@zedpl/cli-linux-x64': '0.9.1',
        '@zedpl/cli-linux-arm64': '0.9.1',
        '@zedpl/cli-darwin-x64': '0.9.1',
      },
    });

    const mockBin = path.join(tmpDir, 'mock_npm_bin');
    const pubLog = path.join(tmpDir, 'published.log');
    await fs.mkdir(mockBin, { recursive: true });
    await fs.writeFile(
      path.join(mockBin, 'npm'),
      [
        '#!/usr/bin/env bash',
        'set -euo pipefail',
        'if [ "$1" = "view" ]; then',
        '  case "$2" in',
        '    @zedpl/cli-linux-x64@0.9.1) echo "0.9.1"; exit 0 ;;',
        '    @zedpl/cli-linux-arm64@0.9.1) exit 0 ;;', // empty stdout must NOT falsely skip!
        '    *) exit 1 ;;',
        '  esac',
        'fi',
        'if [ "$1" = "publish" ]; then',
        `  printf '%s\\n' "$2" >> "${pubLog}"`,
        '  exit 0',
        'fi',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );

    const res = await runCmd(
      'bash',
      [path.join(repoRoot, 'packaging/npm/publish_npm_tarballs.sh'), tgzRoot],
      { env: { ...process.env, NODE_AUTH_TOKEN: '', PATH: `${mockBin}:${process.env.PATH}` } },
    );
    assert.equal(res.status, 0, `P9: publish_npm_tarballs.sh failed: ${res.stderr}`);
    assert.ok(res.stdout.includes('Skipping @zedpl/cli-linux-x64@0.9.1'), `P9: expected skip log, got: ${res.stdout}`);
    const published = (await fs.readFile(pubLog, 'utf8')).trim().split('\n').map((p) => path.basename(p));
    assert.deepEqual(
      published,
      ['b-linux-arm64.tgz', 'c-darwin-x64.tgz', 'cli.tgz'],
      `P9: expected only missing packages published with cli last, got: ${JSON.stringify(published)}`,
    );
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 9. P10 & P11: .rpm/.deb /etc/shells safety — rpm upgrade ($1=1) preserves /etc/shells,
//    rpm uninstall ($1=0) & deb remove ($1=remove) remove it, and missing trailing newline
//    (/bin/fish without \n) produces two clean lines (never /bin/fish/usr/bin/zedsh).
{
  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-p10-p11-site-'));
  try {
    const shellsFile = path.join(tmpDir, 'shells');
    const postinstall = path.join(repoRoot, 'packaging/scripts/postinstall.sh');
    const preremove = path.join(repoRoot, 'packaging/scripts/preremove.sh');

    // P11: Missing trailing newline (/bin/fish without \n -> two clean lines, NOT /bin/fish/usr/bin/zedsh)
    await fs.writeFile(shellsFile, '/bin/fish', 'utf8');
    const rPostFish = await runCmd('sh', [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rPostFish.status, 0, `P11: postinstall failed: ${rPostFish.stderr}`);
    assert.equal(
      await fs.readFile(shellsFile, 'utf8'),
      '/bin/fish\n/usr/bin/zedsh\n',
      'P11: /bin/fish without trailing newline must become two clean lines',
    );

    // P11: Idempotent re-run adds no duplicate line
    const rPostDup = await runCmd('sh', [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rPostDup.status, 0);
    assert.equal(await fs.readFile(shellsFile, 'utf8'), '/bin/fish\n/usr/bin/zedsh\n', 'P11: postinstall must avoid duplicate lines');

    // P10: rpm -U upgrade ($1=1) & deb upgrade ($1=upgrade) preserve /usr/bin/zedsh
    for (const arg of ['1', '2', 'upgrade']) {
      const rKeep = await runCmd('sh', [preremove, arg], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
      assert.equal(rKeep.status, 0);
      assert.equal(
        await fs.readFile(shellsFile, 'utf8'),
        '/bin/fish\n/usr/bin/zedsh\n',
        `P10: preremove.sh ${arg} must preserve /usr/bin/zedsh`,
      );
    }

    // P10: rpm -e uninstall ($1=0) removes /usr/bin/zedsh
    const rRpm0 = await runCmd('sh', [preremove, '0'], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rRpm0.status, 0);
    assert.equal(await fs.readFile(shellsFile, 'utf8'), '/bin/fish\n', 'P10: preremove.sh 0 must remove /usr/bin/zedsh');

    // P10: deb remove ($1=remove) removes /usr/bin/zedsh
    await runCmd('sh', [postinstall], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    const rDebRm = await runCmd('sh', [preremove, 'remove'], { env: { ...process.env, ZED_SHELLS_FILE: shellsFile } });
    assert.equal(rDebRm.status, 0);
    assert.equal(await fs.readFile(shellsFile, 'utf8'), '/bin/fish\n', 'P10: preremove.sh remove must remove /usr/bin/zedsh');

    // P11: COPR spec %post and Dockerfile also guard missing trailing newline
    const coprSpec = await fs.readFile(path.join(repoRoot, 'packaging/copr/zedpl.spec.tmpl'), 'utf8');
    assert.ok(coprSpec.includes('tail -c 1 /etc/shells | wc -l'), 'P11: COPR %post must guard missing trailing newline');
    const dockerfile = await fs.readFile(path.join(repoRoot, 'packaging/Dockerfile'), 'utf8');
    assert.ok(dockerfile.includes('tail -c 1 /etc/shells | wc -l'), 'P11: Dockerfile must guard missing trailing newline');
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 10. P14: Dockerfile requires ZED_VERSION (no 0.0.1 default), Arch packaging aligned across
//     release.yml & publish-single-channel.yml, early release-notes check in Step 1 jobs,
//     and mise-asdf/bin/list-all pagination + SemVer pre-release ordering.
{
  const dockerfile = await fs.readFile(path.join(repoRoot, 'packaging/Dockerfile'), 'utf8');
  assert.ok(!dockerfile.includes('ZED_VERSION=0.0.1'), 'P14: Dockerfile must not default ZED_VERSION=0.0.1');
  assert.ok(dockerfile.includes('test -n "${ZED_VERSION}"'), 'P14: Dockerfile must fail if ZED_VERSION is unset/empty');

  const releaseYml = await fs.readFile(path.join(repoRoot, '.github/workflows/release.yml'), 'utf8');
  const singleYml = await fs.readFile(path.join(repoRoot, '.github/workflows/publish-single-channel.yml'), 'utf8');
  assert.ok(releaseYml.includes('packaging/omarchy/build_arch_packages.sh'), 'P14: release.yml must use shared build_arch_packages.sh');
  assert.ok(singleYml.includes('packaging/omarchy/build_arch_packages.sh'), 'P14: publish-single-channel.yml must use shared build_arch_packages.sh');
  const archScript = await fs.readFile(path.join(repoRoot, 'packaging/omarchy/build_arch_packages.sh'), 'utf8');
  assert.ok(archScript.includes('install -m755 "${src}/bin/zedi" "${pkgroot}/usr/bin/zedi"') && archScript.includes('install -m755 "${src}/bin/zedsh" "${pkgroot}/usr/bin/zedsh"') && !/\bln\s+-sf?\s+zedc\b/.test(archScript), 'P14: Arch package must install standalone zedi/zedsh binaries (no zedc symlinks)');

  // Verify early release-notes check exists in BOTH concurrent Step 1 jobs (cross_os_isa_qemu & build)
  const releaseObj = JSON.parse(
    execFileSync(
      'python3',
      ['-c', "import json, sys, yaml; print(json.dumps(yaml.safe_load(open(sys.argv[1], encoding='utf-8'))))", path.join(repoRoot, '.github/workflows/release.yml')],
      { encoding: 'utf8' },
    ),
  );
  for (const jobName of ['cross_os_isa_qemu', 'build']) {
    const idx = releaseObj.jobs[jobName].steps.findIndex((s) => (s.run || '').includes('docs/RELEASE_NOTES_${TAG_NAME}.md'));
    assert.ok(idx > 0 && idx <= 2, `P14: release.yml job ${jobName} must verify docs/RELEASE_NOTES_\${TAG_NAME}.md immediately after checkout`);
  }

  // SemVer pre-release ordering across multiple pages in mise-asdf/bin/list-all
  const listAllBin = path.join(repoRoot, 'packaging/mise-asdf/bin/list-all');
  await withServer((req, res) => {
    const u = new URL(req.url, 'http://127.0.0.1');
    const page = Number(u.searchParams.get('page') || '1');
    res.writeHead(200, { 'Content-Type': 'application/json' });
    if (page === 1) {
      res.end(JSON.stringify([
        { tag_name: 'v0.10.0', draft: false },
        { tag_name: 'v0.9.1', draft: false },
        { tag_name: 'v0.9.1-rc10', draft: false },
        { tag_name: 'v0.9.1-rc2', draft: false },
      ]));
    } else if (page === 2) {
      res.end(JSON.stringify([
        { tag_name: 'v0.9.1-rc1', draft: false },
        { tag_name: 'v0.9.1-beta.11', draft: false },
        { tag_name: 'v0.9.1-beta.2', draft: false },
        { tag_name: 'v0.9.1-alpha.1', draft: false },
      ]));
    } else if (page === 3) {
      res.end(JSON.stringify([
        { tag_name: 'v0.10.0-alpha.1', draft: false },
        { tag_name: 'v0.9.0', draft: false },
      ]));
    } else {
      res.end('[]');
    }
  }, async (baseUrl) => {
    const r = await runCmd(listAllBin, [], {
      env: { ...process.env, ZED_RELEASES_API_URL: `${baseUrl}/releases`, ZED_RELEASES_PER_PAGE: '4' },
    });
    assert.equal(r.status, 0, `P14: list-all semver pre-release test failed: ${r.stderr}`);
    assert.deepEqual(
      r.stdout.trim().split('\n'),
      ['0.9.0', '0.9.1-alpha.1', '0.9.1-beta.2', '0.9.1-beta.11', '0.9.1-rc1', '0.9.1-rc2', '0.9.1-rc10', '0.9.1', '0.10.0-alpha.1', '0.10.0'],
      'P14: list-all must paginate and sort pre-releases before final releases in exact SemVer order',
    );
  });
}

// 11. Four-standalone-binary (zedc, zedc-cross, zedi, zedsh) & orthogonal backend dynlib regression check:
//     install.sh strips ALL trailing slashes (bin, bin/, bin///), installs all 4 binaries
//     (zedc, zedc-cross, zedi, zedsh) into .local/bin/ and backends into .local/lib/zed/backends/,
//     NEVER creates .local/bin/lib, and verifies zedc-cross --version before atomic swap.
{
  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-v091-site-'));
  try {
    const osName = process.platform === 'darwin' ? 'macos' : 'linux';
    const archName = process.arch === 'arm64' ? 'aarch64' : 'x86_64';
    const target = `${archName}-${osName}`;
    const ver = 'v0.9.1';
    const archiveName = `zedpl-${ver}-${target}.tar.xz`;

    const root = path.join(tmpDir, 'arc');
    const top = path.join(root, `zedpl-${ver}-${target}`);
    await fs.mkdir(path.join(top, 'bin'), { recursive: true });
    await fs.mkdir(path.join(top, 'lib/zed/rt'), { recursive: true });
    await fs.mkdir(path.join(top, 'lib/zed/backends'), { recursive: true });
    for (const bin of ['zedc', 'zedc-cross', 'zedi', 'zedsh']) {
      await fs.writeFile(path.join(top, 'bin', bin), `#!/usr/bin/env sh\necho "${bin} 0.9.1"\n`, { mode: 0o755 });
    }
    await fs.writeFile(path.join(top, 'lib/zed/rt/libzed_rt_pure.a'), '!<arch>\nPURE_RT');
    await fs.writeFile(path.join(top, 'lib/zed/rt/zed_start.o'), 'START_OBJ');
    await fs.writeFile(path.join(top, 'lib/zed/backends/libzed_be_x64.so'), 'BE_X64', { mode: 0o755 });
    const arcPath = path.join(tmpDir, archiveName);
    execFileSync('tar', ['-cJf', arcPath, '-C', root, `zedpl-${ver}-${target}`]);
    const arcBytes = await fs.readFile(arcPath);

    await withServer((req, res) => {
      if (req.url === `/${archiveName}`) {
        res.writeHead(200);
        res.end(arcBytes);
      } else if (req.url === '/SHA256SUMS.txt') {
        res.writeHead(200);
        res.end(`${sha256Hex(arcBytes)}  ${archiveName}\n`);
      } else {
        res.writeHead(404);
        res.end('not found');
      }
    }, async (baseUrl) => {
      const home = path.join(tmpDir, 'home_triple');
      const r = await runCmd(path.join(repoRoot, 'packaging/install.sh'), [], {
        env: cleanChildEnv({
          HOME: home,
          ZED_VERSION: ver,
          ZED_INSTALL_DIR: `${home}/.local/bin///`,
          ZED_DOWNLOAD_BASE_URL: baseUrl,
          ZED_REQUIRE_PURE_RT: '1',
          ZED_REQUIRE_BACKENDS: '1',
          ZED_REQUIRE_CROSS: '1',
        }),
      });
      assert.equal(r.status, 0, `v0.9.1 install.sh failed: ${r.stderr}`);
      for (const bin of ['zedc', 'zedc-cross', 'zedi', 'zedsh']) {
        assert.equal(
          execFileSync(path.join(home, '.local/bin', bin), ['--version'], { encoding: 'utf8' }).trim(),
          `${bin} 0.9.1`,
        );
      }
      assert.equal(
        await fs.readFile(path.join(home, '.local/lib/zed/rt/libzed_rt_pure.a'), 'utf8'),
        '!<arch>\nPURE_RT',
      );
      assert.equal(
        await fs.readFile(path.join(home, '.local/lib/zed/rt/zed_start.o'), 'utf8'),
        'START_OBJ',
      );
      assert.equal(
        await fs.readFile(path.join(home, '.local/lib/zed/backends/libzed_be_x64.so'), 'utf8'),
        'BE_X64',
      );
      await assert.rejects(
        () => fs.access(path.join(home, '.local/bin/lib')),
        'v0.9.1: install.sh must NEVER create .local/bin/lib',
      );
    });
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

// 13. P33: win_and_ecosystem_layout_spec.zed documents & verifies the 4 standalone binaries
//     (zedc, zedc-cross, zedi, zedsh) rather than stale zed-lsp in its specification header.
{
  const winSpecPath = path.join(repoRoot, 'zed/tooling/packaging_v2/win_and_ecosystem_layout_spec.zed');
  const winSpec = await fs.readFile(winSpecPath, 'utf8');
  const headerLines = winSpec.split('\n').slice(0, 25).join('\n');
  for (const bin of ['`zedc`', '`zedc-cross`', '`zedi`', '`zedsh`']) {
    assert.ok(headerLines.includes(bin), `P33: win_and_ecosystem_layout_spec.zed header must name ${bin}`);
  }
  assert.ok(
    !headerLines.includes('zed-lsp'),
    'P33: win_and_ecosystem_layout_spec.zed header must not name stale zed-lsp',
  );
  assert.ok(
    winSpec.includes('canonical_four_binary_names(') && winSpec.includes('"zedc-cross" ++ ext'),
    'P33: win_and_ecosystem_layout_spec.zed must expose canonical_four_binary_names and accept zedc-cross',
  );
}

console.log('PACKAGING_AUDIT_REGRESSIONS_OK');
