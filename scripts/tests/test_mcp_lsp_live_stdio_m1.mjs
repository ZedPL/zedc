#!/usr/bin/env node
// Live interactive stdio MCP regression harness for CODEX_AUDIT.md M1:
// - Spawns `<zedc> mcp --root <root>` (configured via `--bin` / `ZED_MCP_BIN`, defaulting to
//   `zedc` on PATH; skips cleanly ONLY when explicitly requested via `--allow-skip` or
//   `ZED_MCP_ALLOW_SKIP=1`).
// - Keeps the client's stdin write end OPEN for the entire interactive session, sending one
//   newline-delimited JSON-RPC 2.0 request at a time and waiting for the matching response ID
//   before sending the next (catching M1 transport drops and M2 EOF-blocking regressions).
// - Logs process exit code/signal, last method/ID, last matched ID, supervisor/SIGKILL hints,
//   and server stderr independently of stdout on any failure.
// - Exercises initialize + notification, ping, tools/list, repeated queries (numeric + string
//   IDs), error recovery (unknown method + invalid request + malformed JSON followed by valid
//   queries), client disconnect, and clean EOF shutdown.
// - Includes `--self-test` verifying all harness protocol, framing, crash-reporting,
//   timeout/EOF-hang detection, ID-mismatch, and skip-policy logic deterministically with zero
//   external dependencies or hangs.

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(HERE, '../..');
const DEFAULT_TIMEOUT_MS = 15_000;
const DEFAULT_SHUTDOWN_TIMEOUT_MS = 5_000;
const DEFAULT_REPEAT_ROUNDS = 3;

function isExecutableFile(filePath) {
  try {
    const st = fs.statSync(filePath);
    if (!st.isFile()) return false;
    fs.accessSync(filePath, fs.constants.X_OK);
    return true;
  } catch {
    return false;
  }
}

function resolveExecutable(cmd, env = process.env) {
  if (!cmd || typeof cmd !== 'string') return null;
  if (cmd.includes(path.sep) || cmd.includes('/')) {
    const resolved = path.resolve(cmd);
    return isExecutableFile(resolved) ? resolved : null;
  }
  const pathEnv = env.PATH || '';
  for (const dir of pathEnv.split(path.delimiter)) {
    if (!dir) continue;
    const candidate = path.join(dir, cmd);
    if (isExecutableFile(candidate)) return candidate;
  }
  return null;
}

function resolveMcpBinary(opts = {}) {
  const env = opts.env || process.env;
  const requested = opts.bin || env.ZED_MCP_BIN || 'zedc';
  const allowSkip = Boolean(
    opts.allowSkip || env.ZED_MCP_ALLOW_SKIP === '1' || env.ZED_MCP_ALLOW_SKIP === 'true',
  );
  const resolved = resolveExecutable(requested, env);
  if (resolved) {
    return { ok: true, skipped: false, requested, resolved };
  }
  if (allowSkip) {
    return {
      ok: true,
      skipped: true,
      requested,
      resolved: null,
      reason: `MCP binary '${requested}' not found/executable and --allow-skip was explicitly requested`,
    };
  }
  return {
    ok: false,
    skipped: false,
    requested,
    resolved: null,
    reason: `MCP binary '${requested}' not found or not executable (set ZED_MCP_BIN/--bin or pass --allow-skip)`,
  };
}

function parseCliArgs(argv) {
  const opts = {
    selfTest: false,
    live: false,
    bin: null,
    root: REPO_ROOT,
    timeoutMs: DEFAULT_TIMEOUT_MS,
    shutdownTimeoutMs: DEFAULT_SHUTDOWN_TIMEOUT_MS,
    repeat: DEFAULT_REPEAT_ROUNDS,
    allowSkip: false,
    verbose: false,
    targetFile: null,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '--self-test') {
      opts.selfTest = true;
    } else if (arg === '--live') {
      opts.live = true;
    } else if (arg === '--allow-skip') {
      opts.allowSkip = true;
    } else if (arg === '--verbose') {
      opts.verbose = true;
    } else if (arg === '--bin') {
      opts.bin = argv[++i];
    } else if (arg === '--root') {
      opts.root = path.resolve(argv[++i]);
    } else if (arg === '--file') {
      opts.targetFile = argv[++i];
    } else if (arg === '--timeout-ms') {
      opts.timeoutMs = Number(argv[++i]);
    } else if (arg === '--shutdown-timeout-ms') {
      opts.shutdownTimeoutMs = Number(argv[++i]);
    } else if (arg === '--repeat') {
      opts.repeat = Number(argv[++i]);
    } else if (arg === '--help' || arg === '-h') {
      console.log(
        [
          'Usage: node scripts/tests/test_mcp_lsp_live_stdio_m1.mjs [options]',
          '  --self-test                 Run deterministic mock-server protocol tests (no external hangs)',
          '  --live                      Run live stdio MCP session against ZED_MCP_BIN / zedc (default)',
          '  --bin <path>                Override MCP binary (default: $ZED_MCP_BIN or `zedc` on PATH)',
          '  --root <dir>                Workspace root passed to `mcp --root <dir>` (default: repo root)',
          '  --file <path>               Target .zed file for repeated lsp_diagnostics/dev/ports queries',
          '  --repeat <n>                Repeated query rounds (default: 3)',
          '  --timeout-ms <ms>           Per-request response timeout in ms (default: 15000)',
          '  --shutdown-timeout-ms <ms>  Clean EOF shutdown timeout in ms (default: 5000)',
          '  --allow-skip                Skip cleanly (exit 0) ONLY if binary is missing/unexecutable',
          '  --verbose                   Print per-request transcript summary',
        ].join('\n'),
      );
      process.exit(0);
    } else {
      throw new Error(`Unknown argument: ${arg}`);
    }
  }
  if (!Number.isFinite(opts.timeoutMs) || opts.timeoutMs <= 0) {
    throw new Error(`Invalid --timeout-ms: ${opts.timeoutMs}`);
  }
  if (!Number.isFinite(opts.shutdownTimeoutMs) || opts.shutdownTimeoutMs <= 0) {
    throw new Error(`Invalid --shutdown-timeout-ms: ${opts.shutdownTimeoutMs}`);
  }
  if (!Number.isInteger(opts.repeat) || opts.repeat < 1) {
    throw new Error(`Invalid --repeat: ${opts.repeat}`);
  }
  return opts;
}

class LiveStdioMcpError extends Error {
  constructor(message, diagnostics) {
    super(message);
    this.name = 'LiveStdioMcpError';
    this.diagnostics = diagnostics;
  }
}

class LiveStdioMcpClient {
  constructor(command, args, options = {}) {
    this.command = command;
    this.args = args;
    this.cwd = options.cwd || REPO_ROOT;
    this.env = options.env || process.env;
    this.requestTimeoutMs = options.timeoutMs ?? DEFAULT_TIMEOUT_MS;
    this.shutdownTimeoutMs = options.shutdownTimeoutMs ?? DEFAULT_SHUTDOWN_TIMEOUT_MS;
    this.verbose = Boolean(options.verbose);

    this.child = null;
    this.stdinOpen = false;
    this.stdoutBuf = '';
    this.stdoutLines = [];
    this.recentStdout = [];
    this.stderrChunks = [];
    this.lastSent = null;
    this.lastMatched = null;
    this.repliesReceived = 0;
    this.exited = false;
    this.exitCode = null;
    this.exitSignal = null;
    this.stdinOpenAtExit = null;
    this.spawnError = null;

    this._pendingWaiter = null;
    this._exitResolvers = [];
  }

  start() {
    this.child = spawn(this.command, this.args, {
      cwd: this.cwd,
      env: this.env,
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    this.stdinOpen = true;

    this.child.stdin.on('error', (err) => {
      // Ignore EPIPE when the server died unexpectedly; exit diagnostics capture the root cause.
      if (err && err.code !== 'EPIPE') {
        this.stderrChunks.push(`[client-stdin-error] ${err.message}\n`);
      }
    });

    this.child.stdout.setEncoding('utf8');
    this.child.stdout.on('data', (chunk) => {
      this._onStdoutChunk(chunk);
    });

    this.child.stderr.setEncoding('utf8');
    this.child.stderr.on('data', (chunk) => {
      this.stderrChunks.push(chunk);
    });

    this.child.on('error', (err) => {
      this.spawnError = err;
      this._notifyWaiterFailure(`Failed to spawn MCP server: ${err.message}`, 'spawn_error');
    });

    this.child.on('close', (code, signal) => {
      this.exited = true;
      this.exitCode = code;
      this.exitSignal = signal;
      this.stdinOpenAtExit = this.stdinOpen;
      this.stdinOpen = false;
      for (const resolve of this._exitResolvers) {
        resolve({ code, signal });
      }
      this._exitResolvers = [];
      if (this._pendingWaiter) {
        this._notifyWaiterFailure(
          `MCP server closed transport before replying to id=${JSON.stringify(this._pendingWaiter.expectedId)}`,
          'transport_closed',
        );
      }
    });
  }

  _supervisorHint() {
    if (this.exitSignal === 'SIGKILL' || this.exitCode === 137) {
      return 'SIGKILL/status-137 detected (possible external supervisor, OOM killer, or cgroup/signal termination — inspect dmesg/cgroup events)';
    }
    if (this.exitSignal) {
      return `terminated by signal ${this.exitSignal}`;
    }
    if (this.exitCode !== null && this.exitCode !== 0) {
      return `non-zero exit status ${this.exitCode}`;
    }
    return null;
  }

  getDiagnostics(reason = 'error', extra = {}) {
    return {
      reason,
      command: this.command,
      args: this.args,
      pid: this.child?.pid ?? null,
      exited: this.exited,
      exitCode: this.exitCode,
      exitSignal: this.exitSignal,
      stdinOpen: this.stdinOpen,
      stdinOpenAtExit: this.stdinOpenAtExit,
      supervisorHint: this._supervisorHint(),
      lastSent: this.lastSent,
      lastMatched: this.lastMatched,
      repliesReceived: this.repliesReceived,
      stderr: this.stderrChunks.join(''),
      recentStdout: this.recentStdout.slice(-8),
      unterminatedStdoutTail: this.stdoutBuf,
      ...extra,
    };
  }

  _onStdoutChunk(chunk) {
    this.stdoutBuf += chunk;
    let nl = this.stdoutBuf.indexOf('\n');
    while (nl !== -1) {
      let line = this.stdoutBuf.slice(0, nl);
      if (line.endsWith('\r')) line = line.slice(0, -1);
      this.stdoutBuf = this.stdoutBuf.slice(nl + 1);
      if (line.trim().length > 0) {
        this.recentStdout.push(line);
        if (this.recentStdout.length > 16) this.recentStdout.shift();
        this.stdoutLines.push(line);
        this._drainPendingWaiter();
      }
      nl = this.stdoutBuf.indexOf('\n');
    }
  }

  _notifyWaiterFailure(message, reason, extra = {}) {
    const waiter = this._pendingWaiter;
    if (!waiter) return;
    this._pendingWaiter = null;
    clearTimeout(waiter.timer);
    waiter.reject(new LiveStdioMcpError(message, this.getDiagnostics(reason, extra)));
  }

  _drainPendingWaiter() {
    const waiter = this._pendingWaiter;
    if (!waiter || this.stdoutLines.length === 0) return;

    const line = this.stdoutLines.shift();
    let parsed;
    try {
      parsed = JSON.parse(line);
    } catch (err) {
      this._notifyWaiterFailure(
        `Invalid JSON-RPC line on stdout: ${err.message}`,
        'malformed_stdout_json',
        { rawLine: line },
      );
      return;
    }

    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
      this._notifyWaiterFailure('Expected JSON-RPC object response', 'invalid_rpc_envelope', {
        received: parsed,
      });
      return;
    }

    // Ignore unsolicited server notifications (no id) if any occur between replies.
    if (!Object.prototype.hasOwnProperty.call(parsed, 'id') && typeof parsed.method === 'string') {
      if (this.stdoutLines.length > 0) this._drainPendingWaiter();
      return;
    }

    this.repliesReceived += 1;
    const gotId = parsed.id;
    const expectedId = waiter.expectedId;
    const idMatches = waiter.allowNullIdOnError
      ? gotId === expectedId || (gotId === null && Boolean(parsed.error))
      : gotId === expectedId;

    if (!idMatches) {
      this._notifyWaiterFailure(
        `Mismatched JSON-RPC response id: expected ${JSON.stringify(expectedId)}, got ${JSON.stringify(gotId)}`,
        'id_mismatch',
        { expectedId, receivedId: gotId, response: parsed },
      );
      return;
    }

    this._pendingWaiter = null;
    clearTimeout(waiter.timer);
    this.lastMatched = {
      id: gotId,
      method: waiter.method,
      isError: Boolean(parsed.error),
      elapsedMs: Date.now() - waiter.startedAtMs,
    };
    if (this.verbose) {
      console.error(
        `[m1] <= id=${JSON.stringify(gotId)} method=${waiter.method} ok=${!parsed.error} (${this.lastMatched.elapsedMs}ms)`,
      );
    }
    waiter.resolve(parsed);
  }

  _writeLine(rawLine) {
    if (!this.child || !this.stdinOpen || this.exited) {
      throw new LiveStdioMcpError(
        'Cannot write to MCP server: stdin is closed or process already exited',
        this.getDiagnostics('write_after_close'),
      );
    }
    this.child.stdin.write(`${rawLine}\n`);
  }

  sendNotification(method, params = undefined) {
    const payload = params === undefined
      ? { jsonrpc: '2.0', method }
      : { jsonrpc: '2.0', method, params };
    this.lastSent = { id: null, method, notification: true, sentAtMs: Date.now() };
    if (this.verbose) {
      console.error(`[m1] => notification method=${method}`);
    }
    this._writeLine(JSON.stringify(payload));
  }

  async sendRawAndExpectReply(rawLine, meta = {}) {
    if (this._pendingWaiter) {
      throw new Error('Protocol violation: only one in-flight request allowed at a time');
    }
    const expectedId = Object.prototype.hasOwnProperty.call(meta, 'expectedId') ? meta.expectedId : null;
    const method = meta.method || '<raw>';
    const allowNullIdOnError = Boolean(meta.allowNullIdOnError);
    const timeoutMs = meta.timeoutMs ?? this.requestTimeoutMs;
    const startedAtMs = Date.now();

    this.lastSent = { id: expectedId, method, raw: Boolean(meta.raw), sentAtMs: startedAtMs };
    if (this.verbose) {
      console.error(`[m1] => id=${JSON.stringify(expectedId)} method=${method}`);
    }

    return await new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this._notifyWaiterFailure(
          `Timed out after ${timeoutMs}ms waiting for id=${JSON.stringify(expectedId)} (method=${method}) while stdin remained open`,
          'timeout',
          { timeoutMs, expectedId, method },
        );
      }, timeoutMs);

      this._pendingWaiter = {
        expectedId,
        method,
        allowNullIdOnError,
        startedAtMs,
        timer,
        resolve,
        reject,
      };

      try {
        this._writeLine(rawLine);
      } catch (err) {
        clearTimeout(timer);
        this._pendingWaiter = null;
        reject(err);
        return;
      }

      if (this.stdoutLines.length > 0) {
        this._drainPendingWaiter();
      }
    });
  }

  async sendRequest(id, method, params = undefined, opts = {}) {
    const payload = params === undefined
      ? { jsonrpc: '2.0', id, method }
      : { jsonrpc: '2.0', id, method, params };
    return await this.sendRawAndExpectReply(JSON.stringify(payload), {
      expectedId: id,
      method,
      allowNullIdOnError: Boolean(opts.allowNullIdOnError),
      timeoutMs: opts.timeoutMs,
    });
  }

  waitForExit(timeoutMs = this.shutdownTimeoutMs) {
    if (this.exited) {
      return Promise.resolve({ code: this.exitCode, signal: this.exitSignal });
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        reject(
          new LiveStdioMcpError(
            `MCP server did not exit within ${timeoutMs}ms after stdin close`,
            this.getDiagnostics('shutdown_timeout', { timeoutMs }),
          ),
        );
      }, timeoutMs);
      this._exitResolvers.push((res) => {
        clearTimeout(timer);
        resolve(res);
      });
    });
  }

  async closeStdinAndWaitCleanExit(timeoutMs = this.shutdownTimeoutMs) {
    if (this.stdinOpen && this.child && !this.child.stdin.destroyed) {
      this.stdinOpen = false;
      this.child.stdin.end();
    }
    const res = await this.waitForExit(timeoutMs);
    if (res.code !== 0 || res.signal !== null) {
      throw new LiveStdioMcpError(
        `MCP server did not shut down cleanly after stdin EOF (code=${res.code}, signal=${res.signal})`,
        this.getDiagnostics('unclean_shutdown'),
      );
    }
    return res;
  }

  async forceKill() {
    if (!this.child || this.exited) return;
    this.stdinOpen = false;
    try {
      this.child.stdin.destroy();
    } catch {
      // ignore
    }
    try {
      this.child.kill('SIGTERM');
    } catch {
      // ignore
    }
    try {
      await this.waitForExit(1_000);
    } catch {
      try {
        this.child.kill('SIGKILL');
      } catch {
        // ignore
      }
      await this.waitForExit(1_000).catch(() => {});
    }
  }
}

function chooseTargetFile(rootDir, explicitFile) {
  if (explicitFile) return explicitFile;
  const preferred = [
    'zed/selfhost/span/types.zed',
    'zed/lib/math/number_theory.zed',
    'zed/lib/gfx/mipmap_trilinear_aniso.zed',
  ];
  for (const rel of preferred) {
    if (fs.existsSync(path.join(rootDir, rel))) return rel;
  }
  return 'm1_probe_virtual.zed';
}

function assertJsonRpc2Envelope(resp, expectedId) {
  assert.equal(resp.jsonrpc, '2.0', `expected jsonrpc=2.0, got ${JSON.stringify(resp)}`);
  assert.equal(resp.id, expectedId, `expected id=${JSON.stringify(expectedId)}, got ${JSON.stringify(resp.id)}`);
}

async function runInteractiveMcpSession(spec) {
  const {
    command,
    args,
    cwd,
    rootDir,
    targetFile,
    repeat = DEFAULT_REPEAT_ROUNDS,
    timeoutMs = DEFAULT_TIMEOUT_MS,
    shutdownTimeoutMs = DEFAULT_SHUTDOWN_TIMEOUT_MS,
    verbose = false,
  } = spec;

  const client = new LiveStdioMcpClient(command, args, {
    cwd,
    timeoutMs,
    shutdownTimeoutMs,
    verbose,
  });
  client.start();

  const summary = {
    initializeProtocolVersion: null,
    serverName: null,
    toolCount: 0,
    repeatedQueriesCompleted: 0,
    errorRecoveriesCompleted: 0,
    cleanShutdown: false,
    stderrBytes: 0,
  };

  try {
    // 1. Initialize handshake (stdin remains OPEN!)
    const initResp = await client.sendRequest(1, 'initialize', {
      protocolVersion: '2024-11-05',
      capabilities: {},
      clientInfo: { name: 'zed-m1-live-stdio-harness', version: '1.0.0' },
    });
    assertJsonRpc2Envelope(initResp, 1);
    assert.ok(initResp.result && typeof initResp.result === 'object', 'initialize must return result object');
    assert.equal(typeof initResp.result.protocolVersion, 'string', 'initialize must return protocolVersion');
    summary.initializeProtocolVersion = initResp.result.protocolVersion;
    summary.serverName = initResp.result.serverInfo?.name ?? null;

    // 2. Notification (no id, no reply expected) followed immediately by ping
    client.sendNotification('notifications/initialized', {});
    const pingResp = await client.sendRequest(2, 'ping', {});
    assertJsonRpc2Envelope(pingResp, 2);
    assert.ok(Object.prototype.hasOwnProperty.call(pingResp, 'result'), 'ping must return result');

    // 3. tools/list
    const listResp = await client.sendRequest(3, 'tools/list', {});
    assertJsonRpc2Envelope(listResp, 3);
    assert.ok(Array.isArray(listResp.result?.tools), 'tools/list must return result.tools array');
    const toolNames = new Set(listResp.result.tools.map((t) => t?.name).filter(Boolean));
    assert.ok(toolNames.size > 0, 'tools/list must advertise at least one tool');
    summary.toolCount = toolNames.size;

    // 4. Repeated queries with stdin kept OPEN (alternating numeric & string IDs)
    const fileArg = chooseTargetFile(rootDir, targetFile);
    const probeContent = 'PortCaps = [];\nmain() -> int = 0;\n';
    let nextId = 10;

    for (let round = 0; round < repeat; round += 1) {
      const queries = [];
      if (toolNames.has('lsp_diagnostics')) {
        queries.push({
          id: nextId++,
          name: 'lsp_diagnostics',
          arguments: fs.existsSync(path.join(rootDir, fileArg))
            ? { file: fileArg }
            : { file: fileArg, content: probeContent },
        });
      }
      if (toolNames.has('dev')) {
        queries.push({
          id: `m1-dev-r${round}`,
          name: 'dev',
          arguments: { file: fileArg },
        });
      }
      if (toolNames.has('ports')) {
        queries.push({
          id: nextId++,
          name: 'ports',
          arguments: { file: fileArg },
        });
      }
      if (toolNames.has('skills')) {
        queries.push({
          id: `m1-skills-r${round}`,
          name: 'skills',
          arguments: {},
        });
      }
      if (queries.length === 0) {
        const pingId = `m1-ping-r${round}`;
        const r = await client.sendRequest(pingId, 'ping', {});
        assertJsonRpc2Envelope(r, pingId);
        assert.ok(Object.prototype.hasOwnProperty.call(r, 'result'));
        summary.repeatedQueriesCompleted += 1;
        continue;
      }

      for (const q of queries) {
        assert.equal(client.stdinOpen, true, 'stdin must remain open across repeated queries');
        const resp = await client.sendRequest(q.id, 'tools/call', {
          name: q.name,
          arguments: q.arguments,
        });
        assertJsonRpc2Envelope(resp, q.id);
        assert.ok(
          resp.result && Array.isArray(resp.result.content),
          `tools/call(${q.name}) must return MCP content array, got ${JSON.stringify(resp)}`,
        );
        summary.repeatedQueriesCompleted += 1;
      }
    }

    // 5. Invalid requests / errors followed by valid queries (server must stay healthy)
    const unknownMethodId = 'm1-err-unknown-method';
    const errUnknown = await client.sendRequest(unknownMethodId, 'zed_m1_no_such_method', {});
    assertJsonRpc2Envelope(errUnknown, unknownMethodId);
    assert.ok(
      errUnknown.error && typeof errUnknown.error.code === 'number',
      `unknown method must return JSON-RPC error, got ${JSON.stringify(errUnknown)}`,
    );

    const postUnknownPing = await client.sendRequest(901, 'ping', {});
    assertJsonRpc2Envelope(postUnknownPing, 901);
    assert.ok(Object.prototype.hasOwnProperty.call(postUnknownPing, 'result'), 'ping after unknown-method error must succeed');
    summary.errorRecoveriesCompleted += 1;

    // Invalid JSON-RPC request object (missing required `method` field)
    const missingMethodResp = await client.sendRawAndExpectReply(
      JSON.stringify({ jsonrpc: '2.0', id: 902 }),
      { expectedId: 902, method: '<missing-method>', allowNullIdOnError: true, raw: true },
    );
    assert.equal(missingMethodResp.jsonrpc, '2.0');
    assert.ok(
      missingMethodResp.error && typeof missingMethodResp.error.code === 'number',
      `missing-method request must return JSON-RPC error, got ${JSON.stringify(missingMethodResp)}`,
    );

    // Malformed JSON line followed by valid query
    const parseErrResp = await client.sendRawAndExpectReply('{not-valid-json', {
      expectedId: null,
      method: '<parse-error>',
      allowNullIdOnError: true,
      raw: true,
    });
    assert.equal(parseErrResp.jsonrpc, '2.0');
    assert.equal(parseErrResp.id, null);
    assert.ok(
      parseErrResp.error && typeof parseErrResp.error.code === 'number',
      `malformed JSON must return JSON-RPC parse error, got ${JSON.stringify(parseErrResp)}`,
    );

    // Confirm server still answers valid requests after both invalid-request & parse-error
    const postRecoveryId = 'm1-post-error-valid';
    const postRecovery = toolNames.has('skills')
      ? await client.sendRequest(postRecoveryId, 'tools/call', { name: 'skills', arguments: {} })
      : await client.sendRequest(postRecoveryId, 'ping', {});
    assertJsonRpc2Envelope(postRecovery, postRecoveryId);
    assert.ok(
      Object.prototype.hasOwnProperty.call(postRecovery, 'result') && !postRecovery.error,
      `valid query after error must succeed, got ${JSON.stringify(postRecovery)}`,
    );
    summary.errorRecoveriesCompleted += 1;

    // 6. Clean EOF shutdown when client closes stdin
    await client.closeStdinAndWaitCleanExit(shutdownTimeoutMs);
    summary.cleanShutdown = true;
    summary.stderrBytes = Buffer.byteLength(client.stderrChunks.join(''), 'utf8');
    summary.repliesReceived = client.repliesReceived;
    return { summary, diagnostics: client.getDiagnostics('ok') };
  } catch (err) {
    await client.forceKill();
    if (err instanceof LiveStdioMcpError) {
      throw err;
    }
    throw new LiveStdioMcpError(err?.message || String(err), client.getDiagnostics('assertion_failed'));
  }
}

async function runClientDisconnectCheck(spec) {
  const client = new LiveStdioMcpClient(spec.command, spec.args, {
    cwd: spec.cwd,
    timeoutMs: spec.timeoutMs ?? DEFAULT_TIMEOUT_MS,
    shutdownTimeoutMs: spec.shutdownTimeoutMs ?? DEFAULT_SHUTDOWN_TIMEOUT_MS,
    verbose: spec.verbose,
  });
  client.start();
  try {
    const initResp = await client.sendRequest('disc-1', 'initialize', {
      protocolVersion: '2024-11-05',
      capabilities: {},
      clientInfo: { name: 'zed-m1-disconnect-probe', version: '1.0.0' },
    });
    assertJsonRpc2Envelope(initResp, 'disc-1');
    // Abruptly close stdin right after handshake without sending shutdown messages
    await client.closeStdinAndWaitCleanExit(spec.shutdownTimeoutMs ?? DEFAULT_SHUTDOWN_TIMEOUT_MS);
    return client.getDiagnostics('disconnect_ok');
  } catch (err) {
    await client.forceKill();
    if (err instanceof LiveStdioMcpError) throw err;
    throw new LiveStdioMcpError(err?.message || String(err), client.getDiagnostics('disconnect_failed'));
  }
}

// ---------- Deterministic Self-Test Mock MCP Servers ----------

function mockServerScriptSource() {
  return `
const mode = process.argv[2] || 'normal';
let buf = '';
let replyCount = 0;

function writeReply(obj) {
  const line = JSON.stringify(obj) + '\\n';
  if (mode === 'normal' && replyCount % 2 === 1) {
    // Exercise split-chunk NDJSON framing on stdout while writing diagnostics to stderr.
    const mid = Math.max(1, Math.floor(line.length / 2));
    process.stderr.write('[mock-stderr] diagnostic chunk before reply #' + (replyCount + 1) + '\\n');
    process.stdout.write(line.slice(0, mid));
    setTimeout(() => {
      process.stdout.write(line.slice(mid));
    }, 5);
  } else {
    process.stdout.write(line);
  }
  replyCount += 1;
}

if (mode === 'eof_block') {
  // Simulates CODEX_AUDIT M2 bug: waits for stdin EOF before emitting anything.
  process.stderr.write('[mock-eof-block] waiting for stdin EOF\\n');
  let all = '';
  process.stdin.setEncoding('utf8');
  process.stdin.on('data', (c) => { all += c; });
  process.stdin.on('end', () => {
    process.stdout.write(JSON.stringify({ jsonrpc: '2.0', id: 1, result: { delayedBytes: all.length } }) + '\\n');
    process.exit(0);
  });
} else {
  process.stdin.setEncoding('utf8');
  process.stdin.on('data', (chunk) => {
    buf += chunk;
    let idx = buf.indexOf('\\n');
    while (idx !== -1) {
      let line = buf.slice(0, idx);
      if (line.endsWith('\\r')) line = line.slice(0, -1);
      buf = buf.slice(idx + 1);
      idx = buf.indexOf('\\n');
      if (!line.trim()) continue;

      if (mode === 'crash_on_3' && replyCount >= 2) {
        process.stderr.write('[mock-crash] simulating M1 abrupt transport termination (SIGKILL)\\n');
        process.kill(process.pid, 'SIGKILL');
        return;
      }

      let req;
      try {
        req = JSON.parse(line);
      } catch {
        writeReply({ jsonrpc: '2.0', id: null, error: { code: -32700, message: 'parse error' } });
        continue;
      }

      if (!req || typeof req !== 'object' || Array.isArray(req) || typeof req.method !== 'string') {
        const rid = Object.prototype.hasOwnProperty.call(req || {}, 'id') ? req.id : null;
        writeReply({ jsonrpc: '2.0', id: rid, error: { code: -32600, message: 'invalid request' } });
        continue;
      }

      // JSON-RPC notification (no id): do not reply.
      if (!Object.prototype.hasOwnProperty.call(req, 'id')) {
        continue;
      }

      if (mode === 'wrong_id') {
        writeReply({ jsonrpc: '2.0', id: 'wrong-id-999', result: {} });
        continue;
      }

      const id = req.id;
      if (req.method === 'initialize') {
        writeReply({
          jsonrpc: '2.0',
          id,
          result: {
            protocolVersion: '2024-11-05',
            capabilities: { tools: {} },
            serverInfo: { name: 'mock-zedc-mcp', version: '0.0.0-selftest' },
          },
        });
      } else if (req.method === 'ping') {
        writeReply({ jsonrpc: '2.0', id, result: {} });
      } else if (req.method === 'tools/list') {
        writeReply({
          jsonrpc: '2.0',
          id,
          result: {
            tools: [
              { name: 'lsp_diagnostics', description: 'mock diagnostics', inputSchema: { type: 'object' } },
              { name: 'dev', description: 'mock dev', inputSchema: { type: 'object' } },
              { name: 'ports', description: 'mock ports', inputSchema: { type: 'object' } },
              { name: 'skills', description: 'mock skills', inputSchema: { type: 'object' } },
            ],
          },
        });
      } else if (req.method === 'tools/call') {
        const tname = req.params?.name || '';
        const tfile = req.params?.arguments?.file || '';
        writeReply({
          jsonrpc: '2.0',
          id,
          result: {
            content: [{ type: 'text', text: JSON.stringify({ tool: tname, file: tfile, ok: true }) }],
            isError: false,
          },
        });
      } else {
        writeReply({ jsonrpc: '2.0', id, error: { code: -32601, message: 'method not found' } });
      }
    }
  });
  process.stdin.on('end', () => {
    process.stderr.write('[mock-normal] clean EOF shutdown\\n');
    process.exit(0);
  });
}
`;
}


function encodeLspFrame(obj) {
  const body = JSON.stringify(obj);
  const len = Buffer.byteLength(body, "utf8");
  return `Content-Length: ${len}\r\n\r\n${body}`;
}

function extractLspHoverText(result) {
  if (!result || typeof result !== "object") return "";
  const contents = result.contents;
  if (typeof contents === "string") return contents;
  if (Array.isArray(contents)) {
    return contents
      .map((item) => (typeof item === "string" ? item : typeof item?.value === "string" ? item.value : ""))
      .join("\n");
  }
  if (contents && typeof contents === "object" && typeof contents.value === "string") {
    return contents.value;
  }
  return "";
}

function extractLspDefinitionLocation(result) {
  const loc = Array.isArray(result) ? result[0] : result;
  if (!loc || typeof loc !== "object") return null;
  const uri = typeof loc.uri === "string" ? loc.uri : typeof loc.targetUri === "string" ? loc.targetUri : null;
  const range = loc.range || loc.targetSelectionRange || loc.targetRange || null;
  const line = range?.start?.line;
  if (typeof uri !== "string" || typeof line !== "number") return null;
  return { uri, line };
}

function mockLspServerScriptSource() {
  return String.raw`
const mode = process.argv[2] || "normal";
let buf = Buffer.alloc(0);
const docs = new Map();
function send(msg) {
  const out = mode === "missing_jsonrpc" ? { id: msg.id, result: msg.result } : msg;
  const body = JSON.stringify(out);
  process.stdout.write("Content-Length: " + Buffer.byteLength(body, "utf8") + "\r\n\r\n" + body);
}
process.stdin.on("data", (chunk) => {
  buf = Buffer.concat([buf, chunk]);
  while (true) {
    const hdrEnd = buf.indexOf("\r\n\r\n");
    if (hdrEnd === -1) break;
    const hdr = buf.subarray(0, hdrEnd).toString("utf8");
    const m = /Content-Length:\s*(\d+)/i.exec(hdr);
    if (!m) process.exit(2);
    const len = Number.parseInt(m[1], 10);
    const total = hdrEnd + 4 + len;
    if (buf.length < total) break;
    const msg = JSON.parse(buf.subarray(hdrEnd + 4, total).toString("utf8"));
    buf = buf.subarray(total);
    if (msg.method === "initialize") {
      const caps = mode === "empty_caps"
        ? {}
        : { hoverProvider: true, definitionProvider: true, textDocumentSync: 1 };
      send({ jsonrpc: "2.0", id: msg.id, result: { capabilities: caps } });
    } else if (msg.method === "textDocument/didOpen") {
      docs.set(msg.params.textDocument.uri, msg.params.textDocument.text);
    } else if (msg.method === "textDocument/didChange") {
      if (mode !== "stale_did_change") {
        const ch = msg.params.contentChanges?.[0]?.text ?? "";
        docs.set(msg.params.textDocument.uri, ch);
      }
    } else if (msg.method === "textDocument/didClose") {
      docs.delete(msg.params.textDocument.uri);
    } else if (msg.method === "textDocument/hover") {
      if (mode === "null_results") {
        send({ jsonrpc: "2.0", id: msg.id, result: null });
      } else if (mode === "wrong_hover") {
        send({ jsonrpc: "2.0", id: msg.id, result: { contents: { kind: "markdown", value: "something else" } } });
      } else {
        const text = docs.get(msg.params.textDocument.uri) || "";
        const lineText = (text.split("\n")[msg.params.position.line] || "");
        if (lineText.includes("changed_helper") && text.includes("changed_helper(")) {
          send({ jsonrpc: "2.0", id: msg.id, result: { contents: { kind: "markdown", value: "changed_helper -> int" } } });
        } else if (lineText.includes("helper") && text.includes("helper(")) {
          send({ jsonrpc: "2.0", id: msg.id, result: { contents: { kind: "markdown", value: "helper -> int" } } });
        } else {
          send({ jsonrpc: "2.0", id: msg.id, result: null });
        }
      }
    } else if (msg.method === "textDocument/definition") {
      if (mode === "null_results") {
        send({ jsonrpc: "2.0", id: msg.id, result: null });
      } else if (mode === "wrong_def") {
        send({ jsonrpc: "2.0", id: msg.id, result: { uri: "file:///wrong/file.zed", range: { start: { line: 999, character: 0 }, end: { line: 999, character: 6 } } } });
      } else {
        send({ jsonrpc: "2.0", id: msg.id, result: { uri: msg.params.textDocument.uri, range: { start: { line: 1, character: 0 }, end: { line: 1, character: 6 } } } });
      }
    } else if (msg.method === "shutdown") {
      send({ jsonrpc: "2.0", id: msg.id, result: null });
    } else if (msg.method === "exit") {
      process.exit(0);
    }
  }
});
`;
}

async function runInteractiveLspSession({ command, args, cwd, timeoutMs = 5_000, shutdownTimeoutMs = 3_000 }) {
  const child = spawn(command, args, { cwd, stdio: ["pipe", "pipe", "pipe"] });
  let outBuf = Buffer.alloc(0);
  let stderrText = "";
  const replies = new Map();
  const waiters = new Map();

  child.stderr.on("data", (d) => { stderrText += d.toString("utf8"); });
  child.stdout.on("data", (chunk) => {
    outBuf = Buffer.concat([outBuf, chunk]);
    while (true) {
      const hdrEnd = outBuf.indexOf("\r\n\r\n");
      if (hdrEnd === -1) break;
      const hdr = outBuf.subarray(0, hdrEnd).toString("utf8");
      const m = /Content-Length:\s*(\d+)/i.exec(hdr);
      if (!m) break;
      const len = Number.parseInt(m[1], 10);
      const total = hdrEnd + 4 + len;
      if (outBuf.length < total) break;
      const msg = JSON.parse(outBuf.subarray(hdrEnd + 4, total).toString("utf8"));
      outBuf = outBuf.subarray(total);
      if (msg.id !== undefined && msg.id !== null) {
        replies.set(msg.id, msg);
        const w = waiters.get(msg.id);
        if (w) { waiters.delete(msg.id); w(msg); }
      }
    }
  });

  const waitReply = (id) => new Promise((resolve, reject) => {
    if (replies.has(id)) return resolve(replies.get(id));
    const t = setTimeout(() => {
      waiters.delete(id);
      reject(new Error(`LSP timeout waiting for id=${id} (stderr: ${stderrText.slice(0, 400)})`));
    }, timeoutMs);
    waiters.set(id, (msg) => { clearTimeout(t); resolve(msg); });
  });

  const sampleUri = `file://${path.join(cwd, "t91_lsp_probe.zed")}`;
  const sampleSrc = "PortCaps = [];\nhelper(x: int) -> int = x + 1;\nmain() -> int = helper(41);\n";
  const changedSrc =
    "PortCaps = [];\nhelper(x: int) -> int = x + 1;\nchanged_helper(y: int) -> int = y + 2;\nmain() -> int = changed_helper(42);\n";

  try {
    child.stdin.write(encodeLspFrame({
      jsonrpc: "2.0", id: 1, method: "initialize",
      params: { processId: process.pid, rootUri: `file://${cwd}`, capabilities: {} },
    }));
    const initRes = await waitReply(1);
    assertJsonRpc2Envelope(initRes, 1);
    assert.equal(initRes.error, undefined, "LSP initialize must not return JSON-RPC error");
    assert.ok(initRes.result && typeof initRes.result.capabilities === "object", "LSP initialize must return capabilities");
    assert.equal(initRes.result.capabilities.hoverProvider, true, "LSP initialize must advertise hoverProvider: true");
    assert.equal(initRes.result.capabilities.definitionProvider, true, "LSP initialize must advertise definitionProvider: true");

    child.stdin.write(encodeLspFrame({ jsonrpc: "2.0", method: "initialized", params: {} }));
    child.stdin.write(encodeLspFrame({
      jsonrpc: "2.0", method: "textDocument/didOpen",
      params: { textDocument: { uri: sampleUri, languageId: "zed", version: 1, text: sampleSrc } },
    }));

    child.stdin.write(encodeLspFrame({
      jsonrpc: "2.0", id: 2, method: "textDocument/hover",
      params: { textDocument: { uri: sampleUri }, position: { line: 2, character: 16 } },
    }));
    const hoverRes = await waitReply(2);
    assertJsonRpc2Envelope(hoverRes, 2);
    assert.equal(hoverRes.error, undefined, "LSP hover must not return JSON-RPC error");
    const hoverText = extractLspHoverText(hoverRes.result);
    assert.ok(
      hoverText.includes("helper -> int"),
      `LSP hover must contain 'helper -> int', got ${JSON.stringify(hoverRes.result)}`,
    );

    child.stdin.write(encodeLspFrame({
      jsonrpc: "2.0", id: 3, method: "textDocument/definition",
      params: { textDocument: { uri: sampleUri }, position: { line: 2, character: 16 } },
    }));
    const defRes = await waitReply(3);
    assertJsonRpc2Envelope(defRes, 3);
    assert.equal(defRes.error, undefined, "LSP definition must not return JSON-RPC error");
    const defLoc = extractLspDefinitionLocation(defRes.result);
    assert.ok(defLoc !== null, `LSP definition must return a Location, got ${JSON.stringify(defRes.result)}`);
    assert.equal(defLoc.uri, sampleUri, `LSP definition uri must match opened file ${sampleUri}, got ${defLoc.uri}`);
    assert.equal(defLoc.line, 1, `LSP definition line must be 1, got ${defLoc.line}`);

    child.stdin.write(encodeLspFrame({
      jsonrpc: "2.0", method: "textDocument/didChange",
      params: {
        textDocument: { uri: sampleUri, version: 2 },
        contentChanges: [{ text: changedSrc }],
      },
    }));
    child.stdin.write(encodeLspFrame({
      jsonrpc: "2.0", id: 4, method: "textDocument/hover",
      params: { textDocument: { uri: sampleUri }, position: { line: 3, character: 16 } },
    }));
    const changedHoverRes = await waitReply(4);
    assertJsonRpc2Envelope(changedHoverRes, 4);
    assert.equal(changedHoverRes.error, undefined, "LSP post-didChange hover must not return JSON-RPC error");
    const changedHoverText = extractLspHoverText(changedHoverRes.result);
    assert.ok(
      changedHoverText.includes("changed_helper -> int"),
      `LSP post-didChange hover must contain 'changed_helper -> int', got ${JSON.stringify(changedHoverRes.result)}`,
    );

    child.stdin.write(encodeLspFrame({
      jsonrpc: "2.0", method: "textDocument/didClose",
      params: { textDocument: { uri: sampleUri } },
    }));

    child.stdin.write(encodeLspFrame({ jsonrpc: "2.0", id: 5, method: "shutdown", params: null }));
    const sdRes = await waitReply(5);
    assertJsonRpc2Envelope(sdRes, 5);
    assert.equal(sdRes.error, undefined, "LSP shutdown must not return JSON-RPC error");

    child.stdin.write(encodeLspFrame({ jsonrpc: "2.0", method: "exit", params: null }));
    child.stdin.end();

    const exitCode = await new Promise((resolve, reject) => {
      const t = setTimeout(() => { child.kill("SIGKILL"); reject(new Error("LSP exit timeout")); }, shutdownTimeoutMs);
      child.once("exit", (code, sig) => { clearTimeout(t); resolve(sig ? -1 : (code ?? 0)); });
    });
    assert.equal(exitCode, 0, `LSP server must exit cleanly with 0, got ${exitCode}`);
    return {
      initialized: true,
      hoverOk: true,
      definitionOk: true,
      didChangeHoverOk: true,
      cleanShutdown: true,
    };
  } finally {
    if (child.exitCode === null && !child.killed) {
      child.kill("SIGKILL");
    }
  }
}

async function runSelfTest(opts) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'zed-m1-selftest-'));
  const mockPath = path.join(tmpDir, 'mock_mcp_server.mjs');
  fs.writeFileSync(mockPath, mockServerScriptSource(), 'utf8');

  try {
    // 1. Happy path: live interactive session (open stdin, repeated queries, error recovery,
    //    split stdout chunks, independent stderr capture, clean EOF shutdown).
    const happy = await runInteractiveMcpSession({
      command: process.execPath,
      args: [mockPath, 'normal'],
      cwd: REPO_ROOT,
      rootDir: REPO_ROOT,
      repeat: 3,
      timeoutMs: 3_000,
      shutdownTimeoutMs: 2_000,
      verbose: opts.verbose,
    });
    assert.equal(happy.summary.serverName, 'mock-zedc-mcp');
    assert.equal(happy.summary.toolCount, 4);
    assert.equal(happy.summary.repeatedQueriesCompleted, 12);
    assert.equal(happy.summary.errorRecoveriesCompleted, 2);
    assert.equal(happy.summary.cleanShutdown, true);
    assert.ok(happy.diagnostics.stderr.includes('[mock-stderr]'), 'stderr must be captured independently of stdout');
    assert.ok(happy.diagnostics.stderr.includes('clean EOF shutdown'), 'shutdown stderr must be retained');

    // 2. Client disconnect check (abrupt stdin close right after initialize).
    const disc = await runClientDisconnectCheck({
      command: process.execPath,
      args: [mockPath, 'normal'],
      cwd: REPO_ROOT,
      timeoutMs: 3_000,
      shutdownTimeoutMs: 2_000,
      verbose: opts.verbose,
    });
    assert.equal(disc.exitCode, 0);
    assert.equal(disc.exitSignal, null);

    // 3. M1 abrupt transport termination (SIGKILL after 2 replies): must fail closed with
    //    signal, lastSent method/ID, lastMatched ID, supervisor hint, and independent stderr.
    let crashErr = null;
    try {
      await runInteractiveMcpSession({
        command: process.execPath,
        args: [mockPath, 'crash_on_3'],
        cwd: REPO_ROOT,
        rootDir: REPO_ROOT,
        repeat: 1,
        timeoutMs: 3_000,
        shutdownTimeoutMs: 2_000,
        verbose: opts.verbose,
      });
    } catch (err) {
      crashErr = err;
    }
    assert.ok(crashErr instanceof LiveStdioMcpError, 'crash_on_3 must raise LiveStdioMcpError');
    assert.equal(crashErr.diagnostics.reason, 'transport_closed');
    assert.equal(crashErr.diagnostics.exitSignal, 'SIGKILL');
    assert.equal(crashErr.diagnostics.lastSent?.method, 'tools/list');
    assert.equal(crashErr.diagnostics.lastSent?.id, 3);
    assert.equal(crashErr.diagnostics.lastMatched?.id, 2);
    assert.equal(crashErr.diagnostics.repliesReceived, 2);
    assert.equal(crashErr.diagnostics.stdinOpenAtExit, true);
    assert.ok(crashErr.diagnostics.supervisorHint?.includes('SIGKILL'), 'must record SIGKILL supervisor hint');
    assert.ok(
      crashErr.diagnostics.stderr.includes('simulating M1 abrupt transport termination'),
      'stderr must be preserved independently on crash',
    );

    // 4. M2 EOF-blocking regression detection: server waits for stdin EOF -> harness times out
    //    deterministically without hanging and kills child cleanly.
    let hangErr = null;
    try {
      await runInteractiveMcpSession({
        command: process.execPath,
        args: [mockPath, 'eof_block'],
        cwd: REPO_ROOT,
        rootDir: REPO_ROOT,
        repeat: 1,
        timeoutMs: 2_500,
        shutdownTimeoutMs: 1_000,
        verbose: opts.verbose,
      });
    } catch (err) {
      hangErr = err;
    }
    assert.ok(hangErr instanceof LiveStdioMcpError, 'eof_block must raise LiveStdioMcpError');
    assert.equal(hangErr.diagnostics.reason, 'timeout');
    assert.equal(hangErr.diagnostics.lastSent?.method, 'initialize');
    assert.equal(hangErr.diagnostics.lastSent?.id, 1);
    assert.ok(hangErr.diagnostics.stderr.includes('[mock-eof-block]'));

    // 5. Response ID mismatch detection.
    let idErr = null;
    try {
      await runInteractiveMcpSession({
        command: process.execPath,
        args: [mockPath, 'wrong_id'],
        cwd: REPO_ROOT,
        rootDir: REPO_ROOT,
        repeat: 1,
        timeoutMs: 2_000,
        shutdownTimeoutMs: 1_000,
        verbose: opts.verbose,
      });
    } catch (err) {
      idErr = err;
    }
    assert.ok(idErr instanceof LiveStdioMcpError, 'wrong_id must raise LiveStdioMcpError');
    assert.equal(idErr.diagnostics.reason, 'id_mismatch');
    assert.equal(idErr.diagnostics.expectedId, 1);
    assert.equal(idErr.diagnostics.receivedId, 'wrong-id-999');

    // 6. Binary resolution fail-closed vs explicit --allow-skip.
    const missingFail = resolveMcpBinary({
      bin: '/nonexistent/path/to/zedc_missing_m1',
      env: {},
      allowSkip: false,
    });
    assert.equal(missingFail.ok, false);
    assert.equal(missingFail.skipped, false);

    const missingSkip = resolveMcpBinary({
      bin: '/nonexistent/path/to/zedc_missing_m1',
      env: {},
      allowSkip: true,
    });
    assert.equal(missingSkip.ok, true);
    assert.equal(missingSkip.skipped, true);

    // 7. T91: Live Content-Length LSP session self-test (initialize, didOpen, hover, definition, didChange, didClose, shutdown, exit).
    const mockLspPath = path.join(tmpDir, 'mock_lsp_server.mjs');
    fs.writeFileSync(mockLspPath, mockLspServerScriptSource(), 'utf8');
    const lspSelf = await runInteractiveLspSession({
      command: process.execPath,
      args: [mockLspPath],
      cwd: REPO_ROOT,
      timeoutMs: 3_000,
      shutdownTimeoutMs: 2_000,
    });
    assert.equal(lspSelf.initialized, true);
    assert.equal(lspSelf.hoverOk, true);
    assert.equal(lspSelf.definitionOk, true);
    assert.equal(lspSelf.didChangeHoverOk, true);
    assert.equal(lspSelf.cleanShutdown, true);

    // 8. T302 negative controls: bad LSP replies must fail closed.
    for (const badMode of [
      'null_results',
      'wrong_def',
      'wrong_hover',
      'empty_caps',
      'missing_jsonrpc',
      'stale_did_change',
    ]) {
      let failed = false;
      try {
        await runInteractiveLspSession({
          command: process.execPath,
          args: [mockLspPath, badMode],
          cwd: REPO_ROOT,
          timeoutMs: 3_000,
          shutdownTimeoutMs: 2_000,
        });
      } catch {
        failed = true;
      }
      assert.equal(failed, true, `LSP negative control '${badMode}' must fail closed`);
    }

    console.log('MCP_LSP_LIVE_STDIO_M1_SELF_TEST_OK');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

async function runLiveSuite(opts) {
  const binRes = resolveMcpBinary({ bin: opts.bin, allowSkip: opts.allowSkip });
  if (!binRes.ok) {
    console.error(`M1_LIVE_STDIO_FAIL: ${binRes.reason}`);
    process.exit(1);
  }
  if (binRes.skipped) {
    console.log(`MCP_LSP_LIVE_STDIO_M1_SKIPPED: ${binRes.reason}`);
    return;
  }

  const spec = {
    command: binRes.resolved,
    args: ['mcp', '--root', opts.root],
    cwd: opts.root,
    rootDir: opts.root,
    targetFile: opts.targetFile,
    repeat: opts.repeat,
    timeoutMs: opts.timeoutMs,
    shutdownTimeoutMs: opts.shutdownTimeoutMs,
    verbose: opts.verbose,
  };

  try {
    const res = await runInteractiveMcpSession(spec);
    await runClientDisconnectCheck(spec);
    await runInteractiveLspSession({
      command: binRes.resolved,
      args: ['lsp'],
      cwd: opts.root,
      timeoutMs: opts.timeoutMs,
      shutdownTimeoutMs: opts.shutdownTimeoutMs,
    });
    console.log(
      `MCP_LSP_LIVE_STDIO_M1_OK bin=${binRes.resolved} server=${res.summary.serverName ?? 'unknown'} tools=${res.summary.toolCount} repeated=${res.summary.repeatedQueriesCompleted} recoveries=${res.summary.errorRecoveriesCompleted} replies=${res.summary.repliesReceived}`,
    );
  } catch (err) {
    console.error(`M1_LIVE_STDIO_FAIL: ${err.message}`);
    if (err instanceof LiveStdioMcpError) {
      console.error(JSON.stringify(err.diagnostics, null, 2));
    }
    process.exit(1);
  }
}

const opts = parseCliArgs(process.argv.slice(2));
if (opts.selfTest) {
  await runSelfTest(opts);
} else {
  await runLiveSuite(opts);
}
