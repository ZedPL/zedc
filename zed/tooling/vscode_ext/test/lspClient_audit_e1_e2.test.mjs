#!/usr/bin/env node
// Audit verification suite for CODEX E1 & E2 on zed/tooling/vscode_ext/src/lspClient.js.
// Covers:
//   E1: Per-child session isolation (listeners, rx buffers, pending maps, stderr rings),
//       settle-once on exit/parse-error/EPIPE, bounded shutdown grace, and UTF-8-safe
//       stderr capture attached to error diagnostics.
//   E2: MCP single in-flight initialize promise deduplication across concurrent calls,
//       `notifications/initialized` sent after initialize, `{ name, arguments: args }`
//       wire shape for `tools/call`, and clean retry after a failed initialize.

import assert from "node:assert/strict";
import { EventEmitter } from "node:events";
import { createRequire } from "node:module";
import test from "node:test";

const require = createRequire(import.meta.url);
const {
  ZedLspClient,
  ZedMcpClient,
  frameMessage,
  parseFrames,
} = require("../src/lspClient.js");

function createFakeChild(options = {}) {
  const child = new EventEmitter();
  child.pid = Math.floor(Math.random() * 50000) + 1000;
  child.exitCode = null;
  child.signalCode = null;
  child.killed = false;
  child.kills = [];
  child.written = [];

  const stdin = new EventEmitter();
  stdin.destroyed = Boolean(options.stdinDestroyed);
  stdin.ended = false;
  stdin.write = (chunk, encoding, cb) => {
    const callback = typeof encoding === "function" ? encoding : cb;
    if (options.writeError) {
      const err = options.writeError;
      if (callback) {
        queueMicrotask(() => callback(err));
      } else {
        queueMicrotask(() => stdin.emit("error", err));
      }
      return false;
    }
    child.written.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk), "utf8"));
    if (typeof options.onWrite === "function") {
      options.onWrite(chunk, child);
    }
    if (callback) {
      queueMicrotask(() => callback(null));
    }
    return true;
  };
  stdin.end = () => {
    stdin.ended = true;
    stdin.destroyed = true;
  };

  const stdout = new EventEmitter();
  stdout.setEncoding = () => {};
  const stderr = new EventEmitter();

  child.stdin = stdin;
  child.stdout = stdout;
  child.stderr = stderr;
  child.kill = (sig = "SIGTERM") => {
    child.kills.push(sig);
    if (options.ignoreSigterm && sig === "SIGTERM") {
      return true;
    }
    if (child.exitCode === null && child.signalCode === null) {
      child.killed = true;
      child.signalCode = sig;
      queueMicrotask(() => child.emit("exit", null, sig));
    }
    return true;
  };
  child.exitNow = (code = 0, signal = null) => {
    if (child.exitCode !== null || child.signalCode !== null) {
      return;
    }
    child.exitCode = code;
    child.signalCode = signal;
    child.emit("exit", code, signal);
  };
  return child;
}

function parseWrittenJsonLines(child) {
  return Buffer.concat(child.written)
    .toString("utf8")
    .split(/\r?\n/)
    .filter((line) => line.trim().length > 0)
    .map((line) => JSON.parse(line));
}

test("E1: LSP isolates listeners, rx buffers, pending maps, and stderr per child across restarts", async () => {
  const children = [];
  const client = new ZedLspClient("zedc", {
    shutdownTimeoutMs: 60,
    requestTimeoutMs: 500,
    spawn: () => {
      const c = createFakeChild();
      children.push(c);
      return c;
    },
  });

  const p1 = client.request("textDocument/hover", { textDocument: { uri: "file:///a.zed" } });
  assert.equal(children.length, 1);
  const child1 = children[0];
  child1.stderr.emit("data", Buffer.from("child1 fatal trace\n"));
  // Emit a partial frame into child1's rx buffer, then crash child1.
  child1.stdout.emit("data", Buffer.from("Content-Length: 999\r\n\r\n{\"jsonrpc\":"));
  child1.exitNow(17, null);

  await assert.rejects(p1, (err) => {
    assert.match(err.message, /exited \(code 17\)/);
    assert.match(err.message, /child1 fatal trace/);
    assert.equal(err.stderr, "child1 fatal trace");
    return true;
  });

  // Start replacement child2; stale events from child1 must not touch child2.
  const p2 = client.request("zed/liveStatus", {});
  assert.equal(children.length, 2);
  const child2 = children[1];

  child1.stdout.emit("data", frameMessage({ jsonrpc: "2.0", id: 2, result: { stale: true } }));
  child1.stderr.emit("data", Buffer.from("late stale stderr\n"));
  child1.emit("exit", 99, null);

  assert.equal(client.getStderrDiagnostics(), "");
  child2.stdout.emit("data", frameMessage({ jsonrpc: "2.0", id: 2, result: { ok: true } }));
  const res2 = await p2;
  assert.deepEqual(res2, { ok: true });

  await client.shutdownAndExit(60);
});

test("E1: LSP settles pending requests once on malformed frame and enforces bounded SIGTERM->SIGKILL grace", async () => {
  const child = createFakeChild({ ignoreSigterm: true });
  const client = new ZedLspClient("zedc", {
    shutdownTimeoutMs: 80,
    requestTimeoutMs: 500,
    spawn: () => child,
  });

  const p = client.request("zed/astSearch", { query: "fn" });
  child.stderr.emit("data", Buffer.from("corrupt stdout writer\n"));
  child.stdout.emit("data", Buffer.from("Content-Length: 5\r\n\r\n{bad!"));

  await assert.rejects(p, (err) => {
    assert.match(err.message, /corrupt stdout writer/);
    return true;
  });

  // Wait past bounded grace so SIGTERM escalates to SIGKILL.
  await new Promise((r) => setTimeout(r, 140));
  assert.ok(child.kills.includes("SIGTERM"), `expected SIGTERM in ${JSON.stringify(child.kills)}`);
  assert.ok(child.kills.includes("SIGKILL"), `expected SIGKILL in ${JSON.stringify(child.kills)}`);
});

test("E1: LSP bounded shutdownAndExit escalates when child hangs on shutdown request", async () => {
  const child = createFakeChild({ ignoreSigterm: true });
  const client = new ZedLspClient("zedc", {
    shutdownTimeoutMs: 90,
    requestTimeoutMs: 500,
    spawn: () => child,
  });

  client.start();
  const t0 = Date.now();
  await client.shutdownAndExit(90);
  const elapsed = Date.now() - t0;

  assert.ok(elapsed < 800, `shutdownAndExit took too long: ${elapsed}ms`);
  assert.ok(child.kills.includes("SIGTERM"));
  assert.ok(child.kills.includes("SIGKILL"));
  assert.equal(client.proc, null);
});

test("E2: MCP shares ONE in-flight initialize promise, sends notifications/initialized, and uses {name, arguments}", async () => {
  const child = createFakeChild({
    onWrite: (chunk, c) => {
      const lines = String(chunk).split(/\r?\n/).filter(Boolean);
      for (const raw of lines) {
        const msg = JSON.parse(raw);
        if (msg.method === "initialize") {
          setTimeout(() => {
            c.stdout.emit(
              "data",
              JSON.stringify({
                jsonrpc: "2.0",
                id: msg.id,
                result: {
                  protocolVersion: "2024-11-05",
                  capabilities: { tools: {} },
                  serverInfo: { name: "zedc-mcp", version: "0.9.1" },
                },
              }) + "\n"
            );
          }, 20);
        } else if (msg.method === "tools/list") {
          queueMicrotask(() => {
            c.stdout.emit(
              "data",
              JSON.stringify({
                jsonrpc: "2.0",
                id: msg.id,
                result: { tools: [{ name: "zed_check" }] },
              }) + "\n"
            );
          });
        } else if (msg.method === "tools/call") {
          queueMicrotask(() => {
            c.stdout.emit(
              "data",
              JSON.stringify({
                jsonrpc: "2.0",
                id: msg.id,
                result: { echoed: msg.params },
              }) + "\n"
            );
          });
        }
      }
    },
  });

  const client = new ZedMcpClient("zedc", {
    shutdownTimeoutMs: 60,
    requestTimeoutMs: 500,
    spawn: () => child,
  });

  const [toolsRes, callRes1, callRes2] = await Promise.all([
    client.listTools(),
    client.callTool("zed_check", { path: "main.zed", strict: true }),
    client.callTool("zed_fmt", null),
  ]);

  assert.deepEqual(toolsRes, { tools: [{ name: "zed_check" }] });
  assert.deepEqual(callRes1.echoed, {
    name: "zed_check",
    arguments: { path: "main.zed", strict: true },
  });
  assert.deepEqual(callRes2.echoed, {
    name: "zed_fmt",
    arguments: {},
  });

  const sent = parseWrittenJsonLines(child);
  const inits = sent.filter((m) => m.method === "initialize");
  const initNotifs = sent.filter((m) => m.method === "notifications/initialized");
  assert.equal(inits.length, 1, "concurrent MCP callers must share exactly ONE initialize request");
  assert.equal(initNotifs.length, 1, "MCP must send notifications/initialized exactly once");

  const initIdx = sent.findIndex((m) => m.method === "initialize");
  const notifIdx = sent.findIndex((m) => m.method === "notifications/initialized");
  const firstToolIdx = sent.findIndex((m) => m.method === "tools/list" || m.method === "tools/call");
  assert.ok(initIdx >= 0 && notifIdx > initIdx, "notifications/initialized must follow initialize");
  assert.ok(firstToolIdx > notifIdx, "tool calls must wait for notifications/initialized");

  await client.close(60);
});

test("E2: MCP clears initPromise on failure and allows clean retry on next call", async () => {
  let attempt = 0;
  const child = createFakeChild({
    onWrite: (chunk, c) => {
      const lines = String(chunk).split(/\r?\n/).filter(Boolean);
      for (const raw of lines) {
        const msg = JSON.parse(raw);
        if (msg.method === "initialize") {
          attempt += 1;
          queueMicrotask(() => {
            if (attempt === 1) {
              c.stdout.emit(
                "data",
                JSON.stringify({
                  jsonrpc: "2.0",
                  id: msg.id,
                  error: { code: -32000, message: "transient boot error" },
                }) + "\n"
              );
            } else {
              c.stdout.emit(
                "data",
                JSON.stringify({
                  jsonrpc: "2.0",
                  id: msg.id,
                  result: {
                    protocolVersion: "2024-11-05",
                    capabilities: { tools: {} },
                  },
                }) + "\n"
              );
            }
          });
        } else if (msg.method === "tools/list") {
          queueMicrotask(() => {
            c.stdout.emit(
              "data",
              JSON.stringify({ jsonrpc: "2.0", id: msg.id, result: { tools: [] } }) + "\n"
            );
          });
        }
      }
    },
  });

  const client = new ZedMcpClient("zedc", {
    shutdownTimeoutMs: 60,
    requestTimeoutMs: 500,
    spawn: () => child,
  });

  await assert.rejects(client.listTools(), /transient boot error/);
  assert.equal(client.initialized, false);

  const retryRes = await client.listTools();
  assert.deepEqual(retryRes, { tools: [] });
  assert.equal(attempt, 2);

  await client.close(60);
});


test("document events wait for the LSP initialization handshake", async () => {
  const child = createFakeChild();
  const client = new ZedLspClient("zedc", { spawn: () => child });
  const ready = client.initialize();
  const uri = "file:///greeting.zed";
  client.didOpen(uri, "first");
  client.didChange(uri, 2, "second");
  const messages = () => parseFrames(Buffer.concat(child.written)).messages;
  const before = messages().map((message) => message.method);
  child.stdout.emit("data", frameMessage({ jsonrpc: "2.0", id: messages()[0].id, result: {} }));
  await ready;
  assert.deepEqual(before, ["initialize"]);
  assert.deepEqual(messages().map((message) => message.method), [
    "initialize", "initialized", "textDocument/didOpen", "textDocument/didChange",
  ]);
});
