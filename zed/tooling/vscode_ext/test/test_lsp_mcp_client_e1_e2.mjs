import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { EventEmitter } from "node:events";
import { createRequire } from "node:module";
import path from "node:path";
import { PassThrough, Writable } from "node:stream";
import { fileURLToPath } from "node:url";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const require = createRequire(import.meta.url);

const {
  MCP_PROTOCOL_VERSION,
  ZedLspClient,
  ZedMcpClient,
  frameMessage,
  parseFrames,
} = require(path.resolve(__dirname, "../src/lspClient.js"));

function createFakeProc(opts = {}) {
  const proc = new EventEmitter();
  proc.stdin = opts.stdin || new PassThrough();
  proc.stdout = new PassThrough();
  proc.stderr = new PassThrough();
  proc.killed = false;
  proc.exitCode = null;
  proc.killSignals = [];
  proc.kill = (sig) => {
    proc.killed = true;
    const s = sig || "SIGTERM";
    proc.killSignals.push(s);
    if (opts.autoExitOnKill) {
      proc.exitCode = 0;
      setImmediate(() => proc.emit("exit", null, s));
    }
  };
  return proc;
}

function createEpipeStdin() {
  return new Writable({
    write(_chunk, _enc, cb) {
      const err = new Error("write EPIPE");
      err.code = "EPIPE";
      setImmediate(() => {
        cb(err);
      });
    },
  });
}

function waitMs(ms) {
  return new Promise((r) => setTimeout(r, ms));
}

function attachJsonlRecorder(stream) {
  const msgs = [];
  let buf = "";
  stream.on("data", (chunk) => {
    buf += chunk.toString("utf8");
    let nl;
    while ((nl = buf.indexOf("\n")) !== -1) {
      const line = buf.slice(0, nl).trim();
      buf = buf.slice(nl + 1);
      if (line.length > 0) { msgs.push(JSON.parse(line)); }
    }
  });
  return msgs;
}

function spawnInlineNode(script) {
  return spawn(process.execPath, ["-e", script], { stdio: ["pipe", "pipe", "pipe"] });
}

// ============================================================================
// E1.1: Late exit / data / stderr / error from dying child after restart
//       never clobbers replacement session (LSP + MCP).
// ============================================================================
async function testLateExitAfterRestart() {
  // LSP
  {
    const procs = [createFakeProc(), createFakeProc()];
    let idx = 0;
    const lsp = new ZedLspClient("zedc", {
      spawn: () => procs[idx++],
      requestTimeoutMs: 500,
      shutdownTimeoutMs: 80,
    });
    const sent1 = [];
    procs[0].stdin.on("data", (c) => sent1.push(c));
    const p1 = lsp.request("zed/first", {});
    procs[0].stderr.write("child1 crash detail\n");
    procs[0].emit("exit", 1, null);
    await assert.rejects(p1, /child1 crash detail/);

    const sent2 = [];
    procs[1].stdin.on("data", (c) => sent2.push(c));
    const p2 = lsp.request("zed/second", { ok: true });
    assert.equal(lsp.proc, procs[1]);

    // Late events on dying child1 must NEVER affect child2!
    procs[0].stdout.write(Buffer.from("Content-Length: nope\r\n\r\n", "utf8"));
    procs[0].stderr.write("late child1 stderr\n");
    procs[0].stdin.emit("error", Object.assign(new Error("late EPIPE"), { code: "EPIPE" }));
    procs[0].emit("error", new Error("late child1 err"));
    procs[0].emit("exit", 137, "SIGKILL");

    assert.equal(lsp.proc, procs[1]);
    const req2 = parseFrames(Buffer.concat(sent2)).messages[0];
    procs[1].stdout.write(frameMessage({ jsonrpc: "2.0", id: req2.id, result: { ok: 2 } }));
    assert.deepEqual(await p2, { ok: 2 });
  }

  // MCP
  {
    const procs = [createFakeProc(), createFakeProc()];
    let idx = 0;
    const mcp = new ZedMcpClient("zedc", {
      spawn: () => procs[idx++],
      requestTimeoutMs: 500,
      shutdownTimeoutMs: 80,
    });
    const p1 = mcp.request("ping", {});
    procs[0].stderr.write("mcp1 crash\n");
    procs[0].emit("exit", 2, null);
    await assert.rejects(p1, /mcp1 crash/);

    const msgs2 = attachJsonlRecorder(procs[1].stdin);
    const p2 = mcp.request("ping", {});
    assert.equal(mcp.proc, procs[1]);

    procs[0].stdout.write("{invalid-late-json\n");
    procs[0].stderr.write("late mcp1 stderr\n");
    procs[0].stdin.emit("error", Object.assign(new Error("late mcp EPIPE"), { code: "EPIPE" }));
    procs[0].emit("error", new Error("late mcp1 err"));
    procs[0].emit("exit", 9, "SIGKILL");

    assert.equal(mcp.proc, procs[1]);
    await waitMs(10);
    procs[1].stdout.write(JSON.stringify({ jsonrpc: "2.0", id: msgs2[0].id, result: { alive: true } }) + "\n");
    assert.deepEqual(await p2, { alive: true });
  }
}

// ============================================================================
// E1.2: Invalid JSON / malformed header kills detached child with bounded
//       grace AND reconnects cleanly (LSP + MCP, fake + real child).
// ============================================================================
async function testInvalidJsonKillsAndReconnects() {
  // LSP fake child: malformed Content-Length must reject once, detach, kill child1, and reconnect to child2.
  {
    const procs = [createFakeProc(), createFakeProc()];
    let idx = 0;
    const lsp = new ZedLspClient("zedc", {
      spawn: () => procs[idx++],
      requestTimeoutMs: 500,
      shutdownTimeoutMs: 50,
    });
    const p1 = lsp.request("textDocument/hover", {});
    procs[0].stdout.write(Buffer.from("Content-Length: bad\r\n\r\n{}", "utf8"));
    await assert.rejects(p1, /Invalid or missing Content-Length/);
    assert.equal(lsp.proc, null, "LSP must detach child1 immediately on parse error");

    // Reconnect immediately while child1 is being terminated in bounded grace.
    const sent2 = [];
    procs[1].stdin.on("data", (c) => sent2.push(c));
    const p2 = lsp.request("zed/ping", {});
    assert.equal(lsp.proc, procs[1]);
    const req2 = parseFrames(Buffer.concat(sent2)).messages[0];
    procs[1].stdout.write(frameMessage({ jsonrpc: "2.0", id: req2.id, result: { reconnected: true } }));
    assert.deepEqual(await p2, { reconnected: true });

    await waitMs(90);
    assert.equal(procs[0].killed, true, "detached LSP child1 must be killed after parse error");
    assert.ok(procs[0].killSignals.length >= 1, "detached LSP child1 must receive kill signal");
    assert.equal(lsp.proc, procs[1], "killing child1 must not affect child2");
  }

  // MCP fake child: partial + invalid JSON must clear rxText, kill detached child1, and reconnect to child2.
  {
    const procs = [createFakeProc(), createFakeProc()];
    let idx = 0;
    const mcp = new ZedMcpClient("zedc", {
      spawn: () => procs[idx++],
      requestTimeoutMs: 500,
      shutdownTimeoutMs: 50,
    });
    const p1 = mcp.request("tools/list", {});
    procs[0].stdout.write("{\"partial\":123");
    procs[0].stdout.write(" not-json\n");
    await assert.rejects(p1, /JSON|Unexpected|Expected/i);
    assert.equal(mcp.proc, null, "MCP must detach child1 immediately on parse error");

    const msgs2 = attachJsonlRecorder(procs[1].stdin);
    const p2 = mcp.request("tools/list", {});
    assert.equal(mcp.proc, procs[1]);
    await waitMs(10);
    procs[1].stdout.write(JSON.stringify({ jsonrpc: "2.0", id: msgs2[0].id, result: { tools: ["ok"] } }) + "\n");
    assert.deepEqual(await p2, { tools: ["ok"] });

    await waitMs(90);
    assert.equal(procs[0].killed, true, "detached MCP child1 must be killed after parse error");
    assert.equal(mcp.proc, procs[1], "killing child1 must not affect child2");
  }

  // Real spawned MCP child that writes invalid JSON and then hangs (trapping SIGTERM) -> must be SIGKILLed!
  {
    let spawnedChild = null;
    const hangScript = [
      'process.on("SIGTERM", () => {});',
      'process.stdout.write("{broken_json\\n");',
      "setInterval(() => {}, 1000);",
    ].join(" ");
    const mcp = new ZedMcpClient(process.execPath, {
      spawn: () => {
        spawnedChild = spawnInlineNode(hangScript);
        return spawnedChild;
      },
      requestTimeoutMs: 1000,
      shutdownTimeoutMs: 80,
    });
    await assert.rejects(mcp.request("ping", {}), /JSON|Unexpected|Expected/i);
    const exited = await new Promise((resolve) => {
      if (spawnedChild.exitCode !== null || spawnedChild.signalCode !== null) { resolve(true); return; }
      const t = setTimeout(() => resolve(false), 1000);
      spawnedChild.once("exit", () => { clearTimeout(t); resolve(true); });
    });
    assert.equal(exited, true, "real detached MCP child hanging after invalid JSON must be killed");
  }
}

// ============================================================================
// E1.3: Broken pipe (async EPIPE + destroyed stdin) handled cleanly on both
//       LSP and MCP for request() and notify(), with clean recovery.
// ============================================================================
async function testBrokenPipeLspAndMcp() {
  // LSP async EPIPE on request() + notify() + recovery on child2.
  {
    const procs = [createFakeProc({ stdin: createEpipeStdin() }), createFakeProc()];
    let idx = 0;
    const lsp = new ZedLspClient("zedc", {
      spawn: () => procs[idx++],
      requestTimeoutMs: 5000,
      shutdownTimeoutMs: 60,
    });
    const t0 = Date.now();
    await assert.rejects(lsp.request("zed/epipe", {}), /EPIPE/);
    const elapsed = Date.now() - t0;
    assert.ok(elapsed < 1000, `LSP EPIPE must fail promptly, not wait for timeout (${elapsed}ms)`);
    assert.equal(lsp.proc, null, "LSP EPIPE must detach broken child");

    // notify() on destroyed stdin must NOT throw uncaught exception.
    const sent2 = [];
    procs[1].stdin.on("data", (c) => sent2.push(c));
    lsp.start();
    procs[1].stdin.destroy();
    assert.doesNotThrow(() => lsp.notify("initialized", {}));
    assert.equal(lsp.proc, null, "LSP notify write error must detach broken child");
  }

  // MCP async EPIPE on request() + notify() + recovery on child2.
  {
    const procs = [createFakeProc({ stdin: createEpipeStdin() }), createFakeProc()];
    let idx = 0;
    const mcp = new ZedMcpClient("zedc", {
      spawn: () => procs[idx++],
      requestTimeoutMs: 5000,
      shutdownTimeoutMs: 60,
    });
    const t0 = Date.now();
    await assert.rejects(mcp.request("tools/list", {}), /EPIPE/);
    const elapsed = Date.now() - t0;
    assert.ok(elapsed < 1000, `MCP EPIPE must fail promptly, not wait for timeout (${elapsed}ms)`);
    assert.equal(mcp.proc, null, "MCP EPIPE must detach broken child");

    // notify() on destroyed stdin must NOT throw uncaught exception.
    mcp.start();
    procs[1].stdin.destroy();
    assert.doesNotThrow(() => mcp.notify("notifications/initialized", {}));
    assert.equal(mcp.proc, null, "MCP notify write error must detach broken child");
  }
}

// ============================================================================
// E1.4: Unresponsive shutdown timeout + per-session teardown deduplication
//       + bounded stderr tail diagnostics.
// ============================================================================
async function testUnresponsiveShutdownAndBoundedStderr() {
  // Real unresponsive LSP child ignoring shutdown AND SIGTERM -> killed with SIGKILL within bounded grace.
  {
    let childRef = null;
    const script = [
      'process.on("SIGTERM", () => {});',
      'process.stdin.resume();',
      'process.stderr.write("PREFIX_DROP_" + "A".repeat(400) + "TAIL_KEEP_42\\n");',
      "setInterval(() => {}, 1000);",
    ].join(" ");
    const lsp = new ZedLspClient(process.execPath, {
      spawn: () => {
        childRef = spawnInlineNode(script);
        return childRef;
      },
      requestTimeoutMs: 2000,
      shutdownTimeoutMs: 120,
      maxStderrBytes: 128,
    });
    lsp.start();
    for (let w = 0; w < 40 && !lsp.getStderrDiagnostics().includes("TAIL_KEEP_42"); w += 1) {
      await waitMs(25);
    }

    // Concurrent teardown calls must deduplicate cleanly and finish within bounded deadline.
    const t0 = Date.now();
    await Promise.all([lsp.shutdownAndExit(120), lsp.shutdownAndExit(120)]);
    const elapsed = Date.now() - t0;
    assert.ok(elapsed < 1500, `unresponsive shutdownAndExit took too long: ${elapsed}ms`);
    assert.equal(lsp.proc, null);

    // Verify bounded stderr tail retention.
    const diag = lsp.getStderrDiagnostics();
    assert.ok(diag.length <= 128, `stderr diagnostics must be bounded <= 128 bytes, got ${diag.length}`);
    assert.ok(diag.includes("TAIL_KEEP_42"), `stderr must keep tail diagnostics, got: ${diag}`);
    assert.equal(diag.includes("PREFIX_DROP_"), false, "stderr must drop old prefix past bound");

    // Verify real child actually exited (killed).
    const exited = await new Promise((resolve) => {
      if (childRef.exitCode !== null || childRef.signalCode !== null) { resolve(true); return; }
      const t = setTimeout(() => resolve(false), 1000);
      childRef.once("exit", () => { clearTimeout(t); resolve(true); });
    });
    assert.equal(exited, true, "unresponsive LSP child must be killed");
  }

  // Real unresponsive MCP child ignoring stdin EOF AND SIGTERM -> killed within bounded grace.
  {
    let childRef = null;
    const script = [
      'process.on("SIGTERM", () => {});',
      'process.stdin.on("end", () => {});',
      'process.stdin.resume();',
      "setInterval(() => {}, 1000);",
    ].join(" ");
    const mcp = new ZedMcpClient(process.execPath, {
      spawn: () => {
        childRef = spawnInlineNode(script);
        return childRef;
      },
      shutdownTimeoutMs: 120,
    });
    mcp.start();
    await waitMs(40);
    const t0 = Date.now();
    await Promise.all([mcp.close(120), mcp.close(120)]);
    const elapsed = Date.now() - t0;
    assert.ok(elapsed < 1500, `unresponsive mcp.close took too long: ${elapsed}ms`);
    assert.equal(mcp.proc, null);
    const exited = await new Promise((resolve) => {
      if (childRef.exitCode !== null || childRef.signalCode !== null) { resolve(true); return; }
      const t = setTimeout(() => resolve(false), 1000);
      childRef.once("exit", () => { clearTimeout(t); resolve(true); });
    });
    assert.equal(exited, true, "unresponsive MCP child must be killed");
  }
}

// ============================================================================
// E2.1 + E2.2: Concurrent callTool + listTools issues EXACTLY ONE initialize +
//              notifications/initialized, negotiates version & capabilities,
//              retries cleanly after failed init, and sends { name, arguments }.
// ============================================================================
async function testMcpConcurrentInitNegotiationRetryAndWireShape() {
  // Part A: Strict real Node MCP peer subprocess:
  //   - Attempt 1 initialize fails with JSON-RPC -32603 (transient error, child stays alive).
  //   - Attempt 2 concurrent callTool("dev", { file }) + listTools() sends EXACTLY ONE initialize,
  //     negotiates protocolVersion & capabilities, sends notifications/initialized before any tool
  //     call, and sends { name: "dev", arguments: { file: "a.zed" } } (rejecting flattened args!).
  const peerScript = `
    const readline = require("readline");
    const rl = readline.createInterface({ input: process.stdin });
    let initCount = 0;
    let sawInitialized = false;
    function send(obj) { process.stdout.write(JSON.stringify(obj) + "\\n"); }
    rl.on("line", (line) => {
      if (!line.trim()) return;
      const msg = JSON.parse(line);
      if (msg.method === "initialize") {
        initCount += 1;
        if (!msg.params || !msg.params.protocolVersion || !msg.params.capabilities) {
          send({ jsonrpc: "2.0", id: msg.id, error: { code: -32602, message: "missing init negotiation params" } });
          return;
        }
        if (initCount === 1) {
          send({ jsonrpc: "2.0", id: msg.id, error: { code: -32603, message: "transient init failure" } });
          return;
        }
        if (initCount > 2) {
          send({ jsonrpc: "2.0", id: msg.id, error: { code: -32000, message: "duplicate initialize: " + initCount } });
          return;
        }
        send({
          jsonrpc: "2.0",
          id: msg.id,
          result: {
            protocolVersion: msg.params.protocolVersion,
            capabilities: { tools: { listChanged: false }, resources: { subscribe: false } },
            serverInfo: { name: "fake-strict-mcp", version: "1.0.0" },
          },
        });
        return;
      }
      if (msg.method === "notifications/initialized") {
        if (Object.prototype.hasOwnProperty.call(msg, "id")) {
          process.stderr.write("notifications/initialized must not carry id\\n");
          process.exit(9);
        }
        sawInitialized = true;
        return;
      }
      if (!sawInitialized) {
        send({ jsonrpc: "2.0", id: msg.id, error: { code: -32002, message: "tool request before notifications/initialized" } });
        return;
      }
      if (msg.method === "tools/list") {
        send({ jsonrpc: "2.0", id: msg.id, result: { tools: [{ name: "dev" }], initCount } });
        return;
      }
      if (msg.method === "tools/call") {
        const p = msg.params || {};
        if (typeof p.name !== "string" || !p.arguments || typeof p.arguments !== "object" || Object.prototype.hasOwnProperty.call(p, "file")) {
          send({ jsonrpc: "2.0", id: msg.id, error: { code: -32602, message: "bad tools/call wire shape: " + JSON.stringify(p) } });
          return;
        }
        send({ jsonrpc: "2.0", id: msg.id, result: { content: [{ type: "text", text: "ran:" + p.name + ":" + p.arguments.file }], initCount } });
        return;
      }
      send({ jsonrpc: "2.0", id: msg.id, error: { code: -32601, message: "unknown method " + msg.method } });
    });
  `;

  const mcp = new ZedMcpClient(process.execPath, {
    spawn: () => spawnInlineNode(peerScript),
    requestTimeoutMs: 2000,
    shutdownTimeoutMs: 150,
  });

  // Attempt 1: concurrent callTool + listTools share ONE failing initialize -> both reject cleanly.
  const [r1a, r1b] = await Promise.allSettled([
    mcp.callTool("dev", { file: "a.zed" }),
    mcp.listTools(),
  ]);
  assert.equal(r1a.status, "rejected");
  assert.equal(r1b.status, "rejected");
  assert.match(r1a.reason.message, /transient init failure/);
  assert.match(r1b.reason.message, /transient init failure/);
  assert.equal(mcp.initialized, false);

  // Attempt 2: retry concurrently -> issues EXACTLY ONE initialize (initCount === 2), sends
  // notifications/initialized, negotiates protocolVersion & capabilities, and uses { name, arguments }.
  const [callRes, listRes] = await Promise.all([
    mcp.callTool("dev", { file: "a.zed" }),
    mcp.listTools(),
  ]);
  assert.equal(listRes.initCount, 2, "must have sent exactly ONE retry initialize (total 2)");
  assert.equal(callRes.initCount, 2, "must have sent exactly ONE retry initialize (total 2)");
  assert.equal(callRes.content[0].text, "ran:dev:a.zed");
  assert.equal(mcp.protocolVersion, MCP_PROTOCOL_VERSION);
  assert.deepEqual(mcp.serverCapabilities, { tools: { listChanged: false }, resources: { subscribe: false } });
  await mcp.close(150);

  // Part B: Unsupported server protocolVersion must fail negotiation cleanly & allow retry.
  {
    const proc = createFakeProc();
    const sent = attachJsonlRecorder(proc.stdin);
    const mcpNeg = new ZedMcpClient("zedc", {
      spawn: () => proc,
      requestTimeoutMs: 500,
      shutdownTimeoutMs: 60,
    });
    const pBad = mcpNeg.initialize();
    await waitMs(10);
    assert.equal(sent.length, 1);
    proc.stdout.write(JSON.stringify({
      jsonrpc: "2.0",
      id: sent[0].id,
      result: { protocolVersion: "1999-01-01", capabilities: {} },
    }) + "\n");
    await assert.rejects(pBad, /Unsupported MCP protocolVersion/);
    assert.equal(mcpNeg.initialized, false);
    assert.equal(sent.some((m) => m.method === "notifications/initialized"), false);

    // Retry with valid negotiated version succeeds cleanly!
    const pGood = mcpNeg.initialize();
    await waitMs(10);
    assert.equal(sent.length, 2);
    proc.stdout.write(JSON.stringify({
      jsonrpc: "2.0",
      id: sent[1].id,
      result: { protocolVersion: "2024-11-05", capabilities: { tools: {} } },
    }) + "\n");
    await pGood;
    assert.equal(mcpNeg.initialized, true);
    assert.equal(mcpNeg.protocolVersion, "2024-11-05");
    assert.deepEqual(mcpNeg.serverCapabilities, { tools: {} });
    await waitMs(10);
    assert.equal(sent.filter((m) => m.method === "notifications/initialized").length, 1);
    await mcpNeg.close(60);
  }
}

await testLateExitAfterRestart();
await testInvalidJsonKillsAndReconnects();
await testBrokenPipeLspAndMcp();
await testUnresponsiveShutdownAndBoundedStderr();
await testMcpConcurrentInitNegotiationRetryAndWireShape();
console.log("test_lsp_mcp_client_e1_e2.mjs: PASS");
