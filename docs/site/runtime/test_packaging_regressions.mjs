// Behavioral regression tests for PK1, PK2, PK3, D1, D2, D3, R5, R6, S4.
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs/promises';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import { execFileSync, spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, { env: opts.env, stdio: ['ignore', 'pipe', 'pipe'] });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (d) => { stdout += d.toString(); });
    child.stderr.on('data', (d) => { stderr += d.toString(); });
    child.on('error', reject);
    child.on('close', (status) => resolve({ status, stdout, stderr }));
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
  for (const tgt of ['x86_64-linux', 'aarch64-linux', 'x86_64-macos', 'aarch64-macos']) {
    const m = buildSh.match(new RegExp(`v0\\.9\\.0:${tgt}\\)\\s+echo "([0-9a-f]{64})"`));
    assert.ok(m, `missing pinned hash for ${tgt} in build_pure_zed_release.sh`);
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
    const mockInstaller = '#!/usr/bin/env sh\nset -eu\nmkdir -p "$ZED_INSTALL_DIR"\nprintf "%s\\n" "$ZED_VERSION" > "$ZED_INSTALL_DIR/installed.txt"\n';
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
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: '0.9.1',
          ASDF_INSTALL_PATH: path.join(tmpDir, 'bad'),
          ZED_INSTALLER_URL: `${baseUrl}/missing.sh`,
        },
        encoding: 'utf8',
      });
      assert.notEqual(bad.status, 0, 'mise install must fail on HTTP 404');

      // Wrong SHA-256 must fail before execution
      const badSha = await runCmd(installBin, [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: '0.9.1',
          ASDF_INSTALL_PATH: path.join(tmpDir, 'badsha'),
          ZED_INSTALLER_URL: `${baseUrl}/ok.sh`,
          ZED_INSTALLER_SHA256: '0'.repeat(64),
        },
        encoding: 'utf8',
      });
      assert.notEqual(badSha.status, 0, 'mise install must fail on SHA-256 mismatch');

      // Valid download + SHA-256 succeeds
      const okPath = path.join(tmpDir, 'ok');
      const ok = await runCmd(installBin, [], {
        env: {
          ...process.env,
          ASDF_INSTALL_VERSION: '0.9.1',
          ASDF_INSTALL_PATH: okPath,
          ZED_INSTALLER_URL: `${baseUrl}/ok.sh`,
          ZED_INSTALLER_SHA256: mockSha,
        },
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

  // P15: PowerShell PATH update must use CreateSubKey("Environment"), read unexpanded PATH via
  // DoNotExpandEnvironmentNames, compare entries after ExpandEnvironmentVariables, preserve
  // REG_EXPAND_SZ via $EnvKey.SetValue("Path", ..., $WriteKind) (NEVER SetEnvironmentVariable("Path", ...)),
  // and broadcast via a transient dummy User env var.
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
        env: { ...process.env, ZED_VERSION: ver, ZED_INSTALL_DIR: installDir, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/good` },
        encoding: 'utf8',
      });
      assert.equal(r1.status, 0, `install.sh failed on good archive: ${r1.stderr}`);
      assert.equal(execFileSync(path.join(installDir, 'zedc'), ['--version'], { encoding: 'utf8' }).trim(), 'zedc 0.9.1');
      assert.equal(execFileSync(path.join(installDir, 'zedsh'), ['--version'], { encoding: 'utf8' }).trim(), 'zedsh 0.9.1');

      // Broken zedsh --version must FAIL and leave active_bin at 0.9.1 untouched!
      const r2 = await runCmd(installer, [], {
        env: { ...process.env, ZED_VERSION: ver, ZED_INSTALL_DIR: installDir, ZED_DOWNLOAD_BASE_URL: `${baseUrl}/broken` },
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

console.log('PACKAGING_AUDIT_REGRESSIONS_OK');
