"use strict";

const assert = require("assert");
const { EventEmitter } = require("events");
const path = require("path");
const { PassThrough } = require("stream");

const extRoot = path.resolve(__dirname, "..");
const {
  ZedLspClient,
  ZedMcpClient,
  frameMessage,
  parseFrames,
} = require(path.join(extRoot, "src/lspClient.js"));

function createFakeProc() {
  const proc = new EventEmitter();
  proc.stdin = new PassThrough();
  proc.stdout = new PassThrough();
  proc.stderr = new PassThrough();
  proc.killed = false;
  proc.killSignals = [];
  proc.kill = (sig) => {
    proc.killed = true;
    proc.killSignals.push(sig || "SIGTERM");
  };
  return proc;
}

let completedAll = false;
process.on("exit", (code) => {
  if (code === 0 && !completedAll) {
    console.error("lifecycle_mcp_e1_e2.test.js exited before completing all async assertions!");
    process.exitCode = 1;
  }
});

(async () => {
  // E1.1: Per-child scoping for ZedLspClient (stale child data/stderr/exit/error never kills replacement).
  {
    const procs = [createFakeProc(), createFakeProc()];
    let spawnIdx = 0;
    const lsp = new ZedLspClient("zedc", {
      spawn: () => procs[spawnIdx++],
      requestTimeoutMs: 500,
      shutdownTimeoutMs: 80,
    });

    const sent1 = [];
    procs[0].stdin.on("data", (c) => sent1.push(c));
    const p1 = lsp.request("zed/ping1", {});
    assert.strictEqual(spawnIdx, 1);

    // Emit partial garbage on child1 stdout, then simulate unexpected exit on child1.
    procs[0].stdout.write(Buffer.from("Content-Length: 999\r\n\r\n{\"partial\":", "utf8"));
    procs[0].stderr.write(Buffer.from("fatal: child1 crashed\n", "utf8"));
    procs[0].emit("exit", 1, null);
    await assert.rejects(p1, /child1 crashed/);
    assert.ok(lsp.getStderrDiagnostics().includes("child1 crashed"));

    // Now start replacement child2.
    const sent2 = [];
    procs[1].stdin.on("data", (c) => sent2.push(c));
    const p2 = lsp.request("zed/ping2", { ok: true });
    assert.strictEqual(spawnIdx, 2);
    assert.strictEqual(lsp.proc, procs[1]);

    // Stale events on child1 MUST NOT corrupt child2 buffer, stderr, or kill child2!
    procs[0].stdout.write(Buffer.from("Content-Length: bad\r\n\r\n", "utf8"));
    procs[0].stderr.write(Buffer.from("stale child1 stderr\n", "utf8"));
    procs[0].emit("error", new Error("stale child1 error"));
    procs[0].emit("exit", 137, "SIGKILL");

    assert.strictEqual(lsp.proc, procs[1], "stale child1 exit/error must not clear replacement proc");
    const req2 = parseFrames(Buffer.concat(sent2)).messages[0];
    procs[1].stdout.write(frameMessage({ jsonrpc: "2.0", id: req2.id, result: { pong: 2 } }));
    assert.deepStrictEqual(await p2, { pong: 2 });
  }

  // E1.2: Bounded request deadline for ZedLspClient (hung request rejects cleanly + retains stderr).
  {
    const proc = createFakeProc();
    const lsp = new ZedLspClient("zedc", {
      spawn: () => proc,
      requestTimeoutMs: 60,
    });
    const reqP = lsp.request("zed/hung", {});
    proc.stderr.write(Buffer.from("lsp hung on pass X\n", "utf8"));
    const t0 = Date.now();
    await assert.rejects(reqP, /timed out.*lsp hung on pass X/s);
    const elapsed = Date.now() - t0;
    assert.ok(elapsed < 1000, `LSP request timeout took too long: ${elapsed}ms`);
    assert.strictEqual(lsp.pending.size, 0, "timed-out request must be removed from pending");
  }

  // E1.3: Bounded shutdown deadline for ZedLspClient (hung child is force-killed within deadline).
  {
    const proc = createFakeProc();
    const lsp = new ZedLspClient("zedc", {
      spawn: () => proc,
      shutdownTimeoutMs: 60,
      requestTimeoutMs: 60,
    });
    lsp.start();
    const t0 = Date.now();
    await lsp.shutdownAndExit(60);
    const elapsed = Date.now() - t0;
    assert.ok(elapsed < 1000, `shutdownAndExit took too long: ${elapsed}ms`);
    assert.strictEqual(proc.killed, true, "hung LSP child must be killed on shutdown deadline");
    assert.strictEqual(lsp.proc, null);
  }

  // E1.4: Real subprocess stderr retention & bounded ring buffer for ZedLspClient.
  {
    const script = [
      'process.stderr.write("E1_REAL_STDERR_LINE\\n");',
      "setTimeout(() => process.exit(2), 20);",
    ].join(" ");
    const lsp = new ZedLspClient(process.execPath, {
      spawn: (bin) => require("child_process").spawn(bin, ["-e", script], {
        stdio: ["pipe", "pipe", "pipe"],
      }),
      requestTimeoutMs: 2000,
    });
    await assert.rejects(lsp.request("initialize", {}), /E1_REAL_STDERR_LINE/);
    assert.ok(lsp.getStderrDiagnostics().includes("E1_REAL_STDERR_LINE"));
  }

  // E2.1: ZedMcpClient shares ONE in-flight initialize promise, sends notifications/initialized,
  //       and uses { name, arguments } wire format for tools/call.
  {
    const proc = createFakeProc();
    const sentLines = [];
    let rxAcc = "";
    proc.stdin.on("data", (chunk) => {
      rxAcc += chunk.toString("utf8");
      let nl;
      while ((nl = rxAcc.indexOf("\n")) !== -1) {
        const line = rxAcc.slice(0, nl).trim();
        rxAcc = rxAcc.slice(nl + 1);
        if (line.length > 0) { sentLines.push(JSON.parse(line)); }
      }
    });

    const mcp = new ZedMcpClient("zedc", {
      spawn: () => proc,
      requestTimeoutMs: 500,
      shutdownTimeoutMs: 80,
    });

    // Fire 3 concurrent calls before initialize completes.
    const pInit = mcp.initialize();
    const pList = mcp.listTools();
    const pCall = mcp.callTool("lsp_ast_match", {
      pattern: "$x + $x",
      where: [{ same_ast: ["$x", "$y"] }],
    });

    await new Promise((r) => setImmediate(r));
    assert.strictEqual(
      sentLines.length,
      1,
      `expected exactly ONE in-flight initialize request, got: ${JSON.stringify(sentLines)}`
    );
    assert.strictEqual(sentLines[0].method, "initialize");
    const initId = sentLines[0].id;

    // Reply to initialize.
    proc.stdout.write(JSON.stringify({
      jsonrpc: "2.0",
      id: initId,
      result: { protocolVersion: "2024-11-05", capabilities: { tools: {} } },
    }) + "\n");

    await pInit;
    await new Promise((r) => setImmediate(r));

    // Must have sent notifications/initialized (no id!) before tools/list and tools/call.
    assert.ok(sentLines.length >= 4, `expected 4 messages, got ${sentLines.length}`);
    const notif = sentLines[1];
    assert.strictEqual(notif.method, "notifications/initialized");
    assert.strictEqual(
      Object.prototype.hasOwnProperty.call(notif, "id"),
      false,
      "notifications/initialized must be a notification without id"
    );

    const listReq = sentLines.find((m) => m.method === "tools/list");
    const callReq = sentLines.find((m) => m.method === "tools/call");
    assert.ok(listReq, "tools/list request must be sent");
    assert.ok(callReq, "tools/call request must be sent");
    assert.deepStrictEqual(
      callReq.params,
      {
        name: "lsp_ast_match",
        arguments: {
          pattern: "$x + $x",
          where: [{ same_ast: ["$x", "$y"] }],
        },
      },
      "tools/call must use { name, arguments } wire format"
    );

    proc.stdout.write(JSON.stringify({ jsonrpc: "2.0", id: listReq.id, result: { tools: [] } }) + "\n");
    proc.stdout.write(JSON.stringify({
      jsonrpc: "2.0",
      id: callReq.id,
      result: { content: [{ type: "text", text: "ok" }], isError: false },
    }) + "\n");

    assert.deepStrictEqual(await pList, { tools: [] });
    assert.deepStrictEqual(await pCall, { content: [{ type: "text", text: "ok" }], isError: false });
    await mcp.close(50);
  }

  // E2.2: Per-child scoping for ZedMcpClient (stale child exit/data never kills replacement)
  //       + bounded request timeout + bounded close deadline + stderr diagnostics.
  {
    const procs = [createFakeProc(), createFakeProc()];
    let spawnIdx = 0;
    const mcp = new ZedMcpClient("zedc", {
      spawn: () => procs[spawnIdx++],
      requestTimeoutMs: 60,
      shutdownTimeoutMs: 60,
    });

    const pFail = mcp.request("ping", {});
    procs[0].stderr.write(Buffer.from("mcp child1 died\n", "utf8"));
    procs[0].emit("exit", 1, null);
    await assert.rejects(pFail, /mcp child1 died/);
    assert.ok(mcp.getStderrDiagnostics().includes("mcp child1 died"));

    // Replacement child2.
    const sent2 = [];
    procs[1].stdin.on("data", (c) => sent2.push(c.toString("utf8")));
    const pOk = mcp.request("ping", {});
    assert.strictEqual(spawnIdx, 2);

    // Stale child1 emits corrupt JSONL, stderr, error, exit -> must NOT affect child2.
    procs[0].stdout.write("{bad json\n");
    procs[0].stderr.write("stale mcp stderr\n");
    procs[0].emit("error", new Error("stale mcp err"));
    procs[0].emit("exit", 9, "SIGKILL");

    assert.strictEqual(mcp.proc, procs[1]);
    const req2 = JSON.parse(sent2.join("").trim());
    procs[1].stdout.write(JSON.stringify({ jsonrpc: "2.0", id: req2.id, result: {} }) + "\n");
    assert.deepStrictEqual(await pOk, {});

    // Hung request times out cleanly.
    procs[1].stderr.write("mcp hung diag\n");
    await assert.rejects(mcp.request("tools/list", {}), /timed out.*mcp hung diag/s);
    assert.strictEqual(mcp.pending.size, 0);

    // Hung close kills child2 within bounded deadline.
    await mcp.close(50);
    assert.strictEqual(procs[1].killed, true);
    assert.strictEqual(mcp.proc, null);
  }

  completedAll = true;
  console.log("lifecycle_mcp_e1_e2.test.js: PASS");
})().catch((err) => {
  console.error(err);
  process.exit(1);
});
