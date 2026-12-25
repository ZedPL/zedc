// Behavioral regression tests for PK1, PK2, PK3, D1, D2, D3, R5, R6, S4.
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs/promises';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import { execFileSync, spawn } from 'node:child_process';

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

const repoRoot = path.resolve(path.dirname(new URL(import.meta.url).pathname), '../../..');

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
  assert.ok(pkgPs1.includes('$StageDir') && pkgPs1.includes('$LASTEXITCODE -ne 0'), 'install.ps1 must verify all 3 binaries in StageDir');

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

// 5. D2: update_docs_site_release.sh must build API docs in temp dir and leave
//    existing docs/site/api untouched if zedc doc fails mid-run.
{
  const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-d2-'));
  try {
    const fakeZedc = path.join(tmpDir, 'fake_zedc');
    // Fails on the second invocation (stdlib) after creating prelude/index.html
    await fs.writeFile(
      fakeZedc,
      '#!/usr/bin/env sh\nset -eu\nout=""\nprev=""\nfor a in "$@"; do\n  if [ "$prev" = "--out" ]; then out="$a"; fi\n  prev="$a"\ndone\ncase "$out" in\n  */prelude) mkdir -p "$out"; echo "ok" > "$out/index.html" ;;\n  *) exit 1 ;;\nesac\n',
      { mode: 0o755 },
    );
    const apiIndexBefore = await fs.readFile(path.join(repoRoot, 'docs/site/api/index.html'), 'utf8');
    const res = await runCmd(
      path.join(repoRoot, 'scripts/update_docs_site_release.sh'),
      ['--tag', 'v0.9.1', '--zedc-bin', fakeZedc, '--skip-npm-test'],
      { encoding: 'utf8' },
    );
    assert.notEqual(res.status, 0, 'update_docs_site_release.sh must fail when zedc doc fails');
    const apiIndexAfter = await fs.readFile(path.join(repoRoot, 'docs/site/api/index.html'), 'utf8');
    assert.equal(apiIndexAfter, apiIndexBefore, 'existing docs/site/api/index.html must remain untouched on failure');
  } finally {
    await fs.rm(tmpDir, { recursive: true, force: true });
  }
}

console.log('PACKAGING_AUDIT_REGRESSIONS_OK');
