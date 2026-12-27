"use strict";

const { describe, it } = require("node:test");
const assert = require("node:assert/strict");
const { spawn } = require("node:child_process");
const { EventEmitter } = require("node:events");
const path = require("node:path");
const { PassThrough, Writable } = require("node:stream");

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
  proc.signalCode = null;
  proc.killSignals = [];
  proc.kill = (sig) => {
    proc.killed = true;
    const s = sig || "SIGTERM";
    proc.killSignals.push(s);
    if (opts.autoExitOnKill) {
      proc.signalCode = s;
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
      setImmediate(() => cb(err));
    },
  });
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

function waitMs(ms) {
  return new Promise((r) => setTimeout(r, ms));
}

function waitForExit(child, limitMs = 1500) {
  return new Promise((resolve) => {
    if (child.exitCode !== null || child.signalCode !== null) { resolve(true); return; }
    const t = setTimeout(() => resolve(false), limitMs);
    child.once("exit", () => { clearTimeout(t); resolve(true); });
  });
}

describe("CODEX E1: LSP & MCP per-child lifecycle isolation and bounded teardown", () => {
  it("late exit, stdout, stderr, and errors from stale child never corrupt replacement session or leak stderr", async () => {
    // LSP
    {
      const procs = [createFakeProc(), createFakeProc()];
      let idx = 0;
      const lsp = new ZedLspClient("zedc", {
        spawn: () => procs[idx++],
        requestTimeoutMs: 500,
        shutdownTimeoutMs: 80,
      });

      const p1 = lsp.request("zed/one", {});
      procs[0].stderr.write(Buffer.from("child1_fatal_boom\n", "utf8"));
      procs[0].emit("exit", 1, null);
      await assert.rejects(p1, /child1_fatal_boom/);
      assert.match(lsp.getStderrDiagnostics(), /child1_fatal_boom/);

      // Start replacement child2: stale child1 stderr MUST NOT bleed into child2!
      const sent2 = [];
      procs[1].stdin.on("data", (c) => sent2.push(c));
      const p2 = lsp.request("zed/two", { ok: true });
      assert.equal(lsp.proc, procs[1]);
      assert.equal(lsp.getStderrDiagnostics(), "", "fresh replacement child must start with empty stderr diagnostics");

      // Fire late events on stale child1 (corrupt header, stderr, stdin error, proc error, exit).
      procs[0].stdout.write(Buffer.from("Content-Length: nope\r\n\r\n", "utf8"));
      procs[0].stderr.write(Buffer.from("late_stale_stderr\n", "utf8"));
      procs[0].stdin.emit("error", Object.assign(new Error("late EPIPE"), { code: "EPIPE" }));
      procs[0].emit("error", new Error("late child1 error"));
      procs[0].emit("exit", 137, "SIGKILL");

      assert.equal(lsp.proc, procs[1]);
      assert.equal(lsp.getStderrDiagnostics(), "");
      const req2 = parseFrames(Buffer.concat(sent2)).messages[0];
      procs[1].stdout.write(frameMessage({ jsonrpc: "2.0", id: req2.id, result: { ok: 2 } }));
      assert.deepEqual(await p2, { ok: 2 });

      // When child2 exits cleanly with empty stderr, diagnostics must NOT revert to child1's stderr.
      procs[1].emit("exit", 0, null);
      assert.equal(lsp.getStderrDiagnostics(), "");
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
      procs[0].stderr.write("mcp_child1_boom\n");
      procs[0].emit("exit", 2, null);
      await assert.rejects(p1, /mcp_child1_boom/);
      assert.match(mcp.getStderrDiagnostics(), /mcp_child1_boom/);

      const msgs2 = attachJsonlRecorder(procs[1].stdin);
      const p2 = mcp.request("ping", {});
      assert.equal(mcp.proc, procs[1]);
      assert.equal(mcp.getStderrDiagnostics(), "", "replacement MCP child must not inherit prior child stderr");

      procs[0].stdout.write("{broken-late-json\n");
      procs[0].stderr.write("late_mcp_stderr\n");
      procs[0].stdin.emit("error", Object.assign(new Error("late mcp EPIPE"), { code: "EPIPE" }));
      procs[0].emit("error", new Error("late mcp err"));
      procs[0].emit("exit", 9, "SIGKILL");

      assert.equal(mcp.proc, procs[1]);
      await waitMs(10);
      procs[1].stdout.write(JSON.stringify({ jsonrpc: "2.0", id: msgs2[0].id, result: { ok: true } }) + "\n");
      assert.deepEqual(await p2, { ok: true });

      procs[1].emit("exit", 0, null);
      assert.equal(mcp.getStderrDiagnostics(), "");
    }
  });

  it("bounds stderr ring strictly in UTF-8 bytes without splitting multi-byte scalars", async () => {
    const maxBytes = 32;
    const proc = createFakeProc();
    const lsp = new ZedLspClient("zedc", {
      spawn: () => proc,
      maxStderrBytes: maxBytes,
    });
    lsp.start();
    // Write 4-byte emojis and 2-byte accents exceeding maxStderrBytes.
    proc.stderr.write(Buffer.from("café 🎉".repeat(12) + "END_🎉", "utf8"));
    const diag = lsp.getStderrDiagnostics();
    assert.ok(
      Buffer.byteLength(diag, "utf8") <= maxBytes,
      `stderr UTF-8 byte length must be <= ${maxBytes}, got ${Buffer.byteLength(diag, "utf8")}`
    );
    assert.ok(diag.includes("END_🎉"), `stderr ring must retain tail UTF-8 marker, got: ${JSON.stringify(diag)}`);
    assert.equal(diag.includes("\uFFFD"), false, "stderr ring must not split multi-byte UTF-8 scalars");
    proc.emit("exit", 0, null);
  });

  it("detaches, settles pending once, kills with bounded grace, and reconnects on invalid JSON and non-object JSON", async () => {
    // LSP: invalid JSON + non-object `null` JSON-RPC payload + reconnect.
    {
      const procs = [createFakeProc(), createFakeProc(), createFakeProc()];
      let idx = 0;
      const lsp = new ZedLspClient("zedc", {
        spawn: () => procs[idx++],
        requestTimeoutMs: 500,
        shutdownTimeoutMs: 50,
      });

      let rejections = 0;
      const p1 = lsp.request("textDocument/hover", {}).catch((err) => { rejections += 1; throw err; });
      procs[0].stdout.write(Buffer.from("Content-Length: 4\r\n\r\n{bad", "utf8"));
      await assert.rejects(p1, /JSON|Unexpected|Expected/i);
      assert.equal(rejections, 1);
      assert.equal(lsp.proc, null);

      // Child 2 emits valid JSON `null` (non-object JSON-RPC payload) -> must cleanly reject & detach, NOT crash!
      const p2 = lsp.request("textDocument/hover", {});
      procs[1].stdout.write(Buffer.from("Content-Length: 4\r\n\r\nnull", "utf8"));
      await assert.rejects(p2, /Invalid JSON-RPC/i);
      assert.equal(lsp.proc, null);

      // Child 3 reconnects cleanly.
      const sent3 = [];
      procs[2].stdin.on("data", (c) => sent3.push(c));
      const p3 = lsp.request("zed/ok", {});
      const req3 = parseFrames(Buffer.concat(sent3)).messages[0];
      procs[2].stdout.write(frameMessage({ jsonrpc: "2.0", id: req3.id, result: { ok: 3 } }));
      assert.deepEqual(await p3, { ok: 3 });

      await waitMs(80);
      assert.equal(procs[0].killed, true);
      assert.equal(procs[1].killed, true);
      assert.equal(lsp.proc, procs[2]);
      procs[2].emit("exit", 0, null);
    }

    // MCP: non-object `null\n` + malformed JSON + real hanging child killed via SIGKILL.
    {
      const procs = [createFakeProc(), createFakeProc()];
      let idx = 0;
      const mcp = new ZedMcpClient("zedc", {
        spawn: () => procs[idx++],
        requestTimeoutMs: 500,
        shutdownTimeoutMs: 50,
      });

      const p1 = mcp.request("tools/list", {});
      procs[0].stdout.write("null\n");
      await assert.rejects(p1, /Invalid JSON-RPC/i);
      assert.equal(mcp.proc, null);

      const msgs2 = attachJsonlRecorder(procs[1].stdin);
      const p2 = mcp.request("tools/list", {});
      await waitMs(10);
      procs[1].stdout.write(JSON.stringify({ jsonrpc: "2.0", id: msgs2[0].id, result: { tools: [] } }) + "\n");
      assert.deepEqual(await p2, { tools: [] });
      await waitMs(80);
      assert.equal(procs[0].killed, true);
      procs[1].emit("exit", 0, null);
    }

    // Real hanging MCP child after invalid JSON -> SIGTERM ignored -> SIGKILLed within grace.
    {
      let realChild = null;
      const script = [
        'process.on("SIGTERM", () => {});',
        'process.stdout.write("{not_json\\n");',
        "setInterval(() => {}, 1000);",
      ].join(" ");
      const mcp = new ZedMcpClient(process.execPath, {
        spawn: () => { realChild = spawnInlineNode(script); return realChild; },
        requestTimeoutMs: 1000,
        shutdownTimeoutMs: 80,
      });
      await assert.rejects(mcp.request("ping", {}), /JSON|Unexpected|Expected/i);
      assert.equal(await waitForExit(realChild, 1000), true, "hanging broken MCP child must be killed");
    }
  });

  it("handles broken pipe (EPIPE / destroyed stdin) cleanly on request and notify for LSP and MCP", async () => {
    // LSP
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
      assert.ok(Date.now() - t0 < 1000);
      assert.equal(lsp.proc, null);

      lsp.start();
      procs[1].stdin.destroy();
      assert.doesNotThrow(() => lsp.notify("initialized", {}));
      assert.equal(lsp.proc, null);
    }

    // MCP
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
      assert.ok(Date.now() - t0 < 1000);
      assert.equal(mcp.proc, null);

      mcp.start();
      procs[1].stdin.destroy();
      assert.doesNotThrow(() => mcp.notify("notifications/initialized", {}));
      assert.equal(mcp.proc, null);
    }
  });

  it("enforces pending request deadlines and bounded LSP shutdown timeout (both silent hang and post-shutdown hang)", async () => {
    // Pending request deadline
    {
      const proc = createFakeProc();
      const lsp = new ZedLspClient("zedc", { spawn: () => proc, requestTimeoutMs: 50 });
      const reqP = lsp.request("zed/hung", {});
      proc.stderr.write("hung_diag\n");
      await assert.rejects(reqP, /timed out.*hung_diag/s);
      assert.equal(lsp.pending.size, 0);
      proc.emit("exit", 0, null);
    }

    // Real LSP child ignoring shutdown AND SIGTERM
    {
      let childRef = null;
      const script = [
        'process.on("SIGTERM", () => {});',
        "process.stdin.resume();",
        "setInterval(() => {}, 1000);",
      ].join(" ");
      const lsp = new ZedLspClient(process.execPath, {
        spawn: () => { childRef = spawnInlineNode(script); return childRef; },
        shutdownTimeoutMs: 120,
      });
      lsp.start();
      await waitMs(40);
      const t0 = Date.now();
      await Promise.all([lsp.shutdownAndExit(120), lsp.shutdownAndExit(120)]);
      assert.ok(Date.now() - t0 < 1000);
      assert.equal(lsp.proc, null);
      assert.equal(await waitForExit(childRef, 1000), true);
    }

    // Fake LSP child answering `shutdown` immediately, then hanging on `exit` + `SIGTERM`:
    // MUST stay bounded near `timeoutMs` (not wait 100% + another 40%!).
    {
      const proc = createFakeProc();
      let rx = Buffer.alloc(0);
      proc.stdin.on("data", (chunk) => {
        rx = Buffer.concat([rx, chunk]);
        const parsed = parseFrames(rx);
        rx = parsed.remainder;
        for (const msg of parsed.messages) {
          if (msg.method === "shutdown") {
            proc.stdout.write(frameMessage({ jsonrpc: "2.0", id: msg.id, result: null }));
          }
        }
      });
      const lsp = new ZedLspClient("zedc", { spawn: () => proc, shutdownTimeoutMs: 100 });
      lsp.start();
      const t0 = Date.now();
      await lsp.shutdownAndExit(100);
      const elapsed = Date.now() - t0;
      assert.ok(elapsed < 170, `post-shutdown hang exceeded bounded deadline: ${elapsed}ms`);
      assert.deepEqual(proc.killSignals, ["SIGTERM", "SIGKILL"]);
      assert.equal(lsp.proc, null);
    }
  });
});

describe("CODEX E2: MCP single-init deduplication, retry on failure, and wire payload shape", () => {
  it("deduplicates concurrent callTool + listTools into ONE initialize, sends notifications/initialized, and uses { name, arguments }", async () => {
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
            send({ jsonrpc: "2.0", id: msg.id, error: { code: -32602, message: "missing negotiation params" } });
            return;
          }
          if (initCount === 1) {
            send({ jsonrpc: "2.0", id: msg.id, error: { code: -32603, message: "transient init error" } });
            return;
          }
          send({
            jsonrpc: "2.0",
            id: msg.id,
            result: {
              protocolVersion: msg.params.protocolVersion,
              capabilities: { tools: {} },
            },
          });
          return;
        }
        if (msg.method === "notifications/initialized") {
          if (Object.prototype.hasOwnProperty.call(msg, "id")) {
            process.exit(9);
          }
          sawInitialized = true;
          return;
        }
        if (!sawInitialized) {
          send({ jsonrpc: "2.0", id: msg.id, error: { code: -32002, message: "request before notifications/initialized" } });
          return;
        }
        if (msg.method === "tools/list") {
          send({ jsonrpc: "2.0", id: msg.id, result: { tools: [{ name: "dev" }], initCount } });
          return;
        }
        if (msg.method === "tools/call") {
          const p = msg.params || {};
          if (typeof p.name !== "string" || !p.arguments || typeof p.arguments !== "object" || Object.prototype.hasOwnProperty.call(p, "file")) {
            send({ jsonrpc: "2.0", id: msg.id, error: { code: -32602, message: "bad tools/call shape" } });
            return;
          }
          send({ jsonrpc: "2.0", id: msg.id, result: { content: [{ type: "text", text: p.name + ":" + p.arguments.file }], initCount } });
          return;
        }
        send({ jsonrpc: "2.0", id: msg.id, error: { code: -32601, message: "unknown" } });
      });
    `;

    const mcp = new ZedMcpClient(process.execPath, {
      spawn: () => spawnInlineNode(peerScript),
      requestTimeoutMs: 2000,
      shutdownTimeoutMs: 120,
    });

    // Attempt 1 fails -> initPromise resets for clean retry.
    const [r1, r2] = await Promise.allSettled([
      mcp.callTool("dev", { file: "app.zed" }),
      mcp.listTools(),
    ]);
    assert.equal(r1.status, "rejected");
    assert.equal(r2.status, "rejected");
    assert.match(r1.reason.message, /transient init error/);
    assert.equal(mcp.initialized, false);

    // Attempt 2 concurrent calls -> ONE retry initialize (total initCount === 2),
    // notifications/initialized sent, standard { name, arguments } shape.
    const [callRes, listRes] = await Promise.all([
      mcp.callTool("dev", { file: "app.zed" }),
      mcp.listTools(),
    ]);
    assert.equal(callRes.initCount, 2);
    assert.equal(listRes.initCount, 2);
    assert.equal(callRes.content[0].text, "dev:app.zed");
    assert.equal(mcp.protocolVersion, MCP_PROTOCOL_VERSION);
    await mcp.close(120);
  });

  it("deduplicates concurrent callTool + listTools over a fake spawn process (CODEX E2 / CLAUDE D20)", async () => {
    const recorded = [];
    const notifications = [];
    let spawnCount = 0;
    const mcp = new ZedMcpClient("zedc", {
      spawn: () => {
        spawnCount += 1;
        const proc = createFakeProc({ autoExitOnKill: true });
        let buf = "";
        proc.stdin.on("data", (chunk) => {
          buf += chunk.toString("utf8");
          let nl;
          while ((nl = buf.indexOf("\n")) !== -1) {
            const line = buf.slice(0, nl).trim();
            buf = buf.slice(nl + 1);
            if (!line) { continue; }
            const msg = JSON.parse(line);
            if (msg.id === undefined) {
              notifications.push({ method: msg.method, params: msg.params });
              continue;
            }
            recorded.push({ method: msg.method, params: msg.params });
            if (msg.method === "initialize") {
              setTimeout(() => {
                proc.stdout.write(JSON.stringify({
                  jsonrpc: "2.0",
                  id: msg.id,
                  result: { protocolVersion: MCP_PROTOCOL_VERSION, capabilities: { tools: {} } },
                }) + "\n");
              }, 10);
            } else {
              proc.stdout.write(JSON.stringify({
                jsonrpc: "2.0",
                id: msg.id,
                result: { ok: msg.method, params: msg.params },
              }) + "\n");
            }
          }
        });
        return proc;
      },
      requestTimeoutMs: 2000,
      shutdownTimeoutMs: 120,
    });

    const [callRes, listRes] = await Promise.all([
      mcp.callTool("dev", { file: "main.zed" }),
      mcp.listTools(),
    ]);
    assert.equal(spawnCount, 1, "expected exactly 1 spawned fake process");
    const initReqs = recorded.filter((r) => r.method === "initialize");
    assert.equal(initReqs.length, 1, `expected exactly 1 initialize, got ${initReqs.length}`);
    assert.equal(initReqs[0].params.protocolVersion, MCP_PROTOCOL_VERSION);
    assert.equal(notifications.filter((n) => n.method === "notifications/initialized").length, 1);
    assert.deepEqual(callRes.params, { name: "dev", arguments: { file: "main.zed" } });
    assert.deepEqual(listRes.params, {});
    await mcp.close(120);
  });

  it("does not detect test-replaced request/notify methods to bypass spawn (CLAUDE D20)", async () => {
    let spawnCount = 0;
    const notifications = [];
    const mcp = new ZedMcpClient("zedc", {
      spawn: () => {
        spawnCount += 1;
        const proc = createFakeProc({ autoExitOnKill: true });
        let buf = "";
        proc.stdin.on("data", (chunk) => {
          buf += chunk.toString("utf8");
          let nl;
          while ((nl = buf.indexOf("\n")) !== -1) {
            const line = buf.slice(0, nl).trim();
            buf = buf.slice(nl + 1);
            if (!line) { continue; }
            const msg = JSON.parse(line);
            if (msg.id === undefined) {
              notifications.push(msg.method);
              continue;
            }
            proc.stdout.write(JSON.stringify({
              jsonrpc: "2.0",
              id: msg.id,
              result: { protocolVersion: MCP_PROTOCOL_VERSION, capabilities: { tools: {} } },
            }) + "\n");
          }
        });
        return proc;
      },
      requestTimeoutMs: 2000,
      shutdownTimeoutMs: 120,
    });
    mcp.request = () => { throw new Error("initialize must not branch on replaced request"); };
    await mcp.initialize();
    assert.equal(spawnCount, 1, "initialize must spawn child even if request is replaced");
    assert.equal(mcp.initialized, true);
    assert.equal(notifications.filter((m) => m === "notifications/initialized").length, 1);
    await mcp.close(120);
  });

  it("CODEX E1 pi58b: initialized write failure, closed-session fail-fast, post-parse teardown await, safe Content-Length, split UTF-8", async () => {
    // 1. LSP initialize() broken pipe on 'initialized' notification must reject & stay uninitialized.
    {
      const proc = createFakeProc();
      let rx = Buffer.alloc(0);
      proc.stdin.on("data", (chunk) => {
        rx = Buffer.concat([rx, chunk]);
        const parsed = parseFrames(rx);
        rx = parsed.remainder;
        for (const msg of parsed.messages) {
          if (msg.method === "initialize") {
            proc.stdin.destroy();
            proc.stdout.write(frameMessage({ jsonrpc: "2.0", id: msg.id, result: { capabilities: {} } }));
          }
        }
      });
      const lsp = new ZedLspClient("zedc", { spawn: () => proc, shutdownTimeoutMs: 40 });
      await assert.rejects(lsp.initialize(), /Failed to send LSP initialized/i);
      assert.equal(lsp.initialized, false);
      assert.equal(lsp.proc, null);
    }

    // 2. Closed-session _requestOnTarget fails fast (well under 5000ms request timeout).
    {
      const proc = createFakeProc();
      const lsp = new ZedLspClient("zedc", { spawn: () => proc, requestTimeoutMs: 5000, shutdownTimeoutMs: 40 });
      lsp.start();
      const s = lsp._session;
      proc.emit("exit", 1, null);
      const t0 = Date.now();
      await assert.rejects(lsp._requestOnTarget(proc, s, "zed/late", {}), /session is closed/i);
      assert.ok(Date.now() - t0 < 500);
    }
    {
      const proc = createFakeProc();
      const mcp = new ZedMcpClient("zedc", { spawn: () => proc, requestTimeoutMs: 5000, shutdownTimeoutMs: 40 });
      mcp.start();
      const s = mcp._session;
      proc.emit("exit", 1, null);
      const t0 = Date.now();
      await assert.rejects(mcp._requestOnTarget(proc, s, "ping", {}), /session is closed/i);
      assert.ok(Date.now() - t0 < 500);
    }

    // 3. shutdownAndExit() / close() after parse failure awaits the detached child's bounded teardown.
    {
      const proc = createFakeProc();
      const lsp = new ZedLspClient("zedc", { spawn: () => proc, shutdownTimeoutMs: 60 });
      const p1 = lsp.request("zed/bad", {});
      proc.stdout.write(Buffer.from("Content-Length: 99999999999999999999\r\n\r\n{}", "utf8"));
      await assert.rejects(p1, /Content-Length/i);
      assert.equal(lsp.proc, null);
      await lsp.shutdownAndExit(60);
      assert.deepEqual(proc.killSignals, ["SIGTERM", "SIGKILL"]);
    }
    {
      const proc = createFakeProc();
      const mcp = new ZedMcpClient("zedc", { spawn: () => proc, shutdownTimeoutMs: 60 });
      const p1 = mcp.request("ping", {});
      proc.stdout.write("{bad_json\n");
      await assert.rejects(p1, /JSON|Unexpected|Expected/i);
      assert.equal(mcp.proc, null);
      await mcp.close(60);
      assert.deepEqual(proc.killSignals, ["SIGTERM", "SIGKILL"]);
    }

    // 4. LSP shutdownAndExit() detaches before postWait so replacement starts clean child2.
    {
      const procs = [createFakeProc(), createFakeProc()];
      let idx = 0;
      let rx0 = Buffer.alloc(0);
      procs[0].stdin.on("data", (chunk) => {
        rx0 = Buffer.concat([rx0, chunk]);
        const parsed = parseFrames(rx0);
        rx0 = parsed.remainder;
        for (const msg of parsed.messages) {
          if (msg.method === "shutdown") {
            procs[0].stdout.write(frameMessage({ jsonrpc: "2.0", id: msg.id, result: null }));
          }
        }
      });
      const sent1 = [];
      procs[1].stdin.on("data", (c) => sent1.push(c));
      const lsp = new ZedLspClient("zedc", { spawn: () => procs[idx++], shutdownTimeoutMs: 120 });
      lsp.start();
      const sdP = lsp.shutdownAndExit(120);
      await waitMs(15);
      const p2 = lsp.request("zed/new", {});
      assert.equal(lsp.proc, procs[1]);
      const req2 = parseFrames(Buffer.concat(sent1)).messages[0];
      procs[1].stdout.write(frameMessage({ jsonrpc: "2.0", id: req2.id, result: { ok: 42 } }));
      assert.deepEqual(await p2, { ok: 42 });
      await sdP;
      assert.equal(lsp.proc, procs[1]);
      procs[1].emit("exit", 0, null);
    }

    // 5. MCP decodes multi-byte UTF-8 split across raw Buffer chunks & isolates across restart.
    {
      const mkRawProc = () => {
        const p = createFakeProc();
        p.stdout = new EventEmitter();
        return p;
      };
      const procs = [mkRawProc(), mkRawProc()];
      let idx = 0;
      const mcp = new ZedMcpClient("zedc", { spawn: () => procs[idx++], shutdownTimeoutMs: 40 });
      const msgs0 = attachJsonlRecorder(procs[0].stdin);
      const p0 = mcp.request("echo", {});
      await waitMs(10);
      const full0 = Buffer.from(
        JSON.stringify({ jsonrpc: "2.0", id: msgs0[0].id, result: { txt: "café 🎉" } }) + "\n",
        "utf8"
      );
      const emojiIdx = full0.indexOf(0xf0);
      procs[0].stdout.emit("data", full0.subarray(0, emojiIdx + 2));
      procs[0].stdout.emit("data", full0.subarray(emojiIdx + 2));
      const r0 = await p0;
      assert.equal(r0.txt, "café 🎉");

      // Leave incomplete multi-byte lead byte on child0, crash child0, verify child1 clean.
      const pBad = mcp.request("echo", {});
      procs[0].stdout.emit("data", Buffer.from([0xf0, 0x9f]));
      procs[0].emit("exit", 1, null);
      await assert.rejects(pBad, /exited \(code 1\)/);

      const msgs1 = attachJsonlRecorder(procs[1].stdin);
      const p1 = mcp.request("echo", {});
      await waitMs(10);
      procs[1].stdout.emit("data", Buffer.from(
        JSON.stringify({ jsonrpc: "2.0", id: msgs1[0].id, result: { txt: "clean" } }) + "\n",
        "utf8"
      ));
      assert.deepEqual(await p1, { txt: "clean" });
      procs[1].emit("exit", 0, null);
    }
  });
});
