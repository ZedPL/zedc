"use strict";

const assert = require("assert");
const fs = require("fs");
const os = require("os");
const path = require("path");
const { execFileSync } = require("child_process");
const { EventEmitter } = require("events");
const { PassThrough } = require("stream");

const extRoot = path.resolve(__dirname, "..");
const repoRoot = path.resolve(extRoot, "../../..");
const {
  ZedLspClient,
  fileUriToFsPath,
  findNearestManifestRoot,
  fsPathToFileUri,
  parseFrames,
} = require(path.join(extRoot, "src/lspClient.js"));
const ext = require(path.join(extRoot, "src/extension.js"));

function frame(obj) {
  const body = Buffer.from(JSON.stringify(obj), "utf8");
  return Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "utf8"), body]);
}

function createFakeProc() {
  const proc = new EventEmitter();
  proc.stdin = new PassThrough();
  proc.stdout = new PassThrough();
  proc.stderr = new PassThrough();
  proc.kill = () => { proc.killed = true; };
  return proc;
}

let completedAll = false;
process.on("exit", (code) => {
  if (code === 0 && !completedAll) {
    console.error("audit_regressions.test.js exited before completing all async assertions!");
    process.exitCode = 1;
  }
});

(async () => {
  // 1. Strict Content-Length framing rejects malformed headers like "10abc" and resets cleanly.
  const client = new ZedLspClient("zedc", {
    workspaceFolders: [{ uri: "file:///ws-a", name: "ws-a" }],
  });
  const proc = createFakeProc();
  const sent = [];
  proc.stdin.on("data", (chunk) => sent.push(chunk.toString("utf8")));
  client.proc = proc;
  client.initialized = true;
  proc.stdout.on("data", (chunk) => client._onData(chunk));

  const badPending = new Promise((resolve, reject) => {
    client.pending.set(98, { resolve, reject });
  });
  proc.stdout.write(Buffer.from("Content-Length: 10abc\r\n\r\n0123456789", "utf8"));
  await assert.rejects(badPending, /Invalid or missing Content-Length header/);
  assert.strictEqual(client.rxBuffer.length, 0);
  const pending = new Promise((resolve, reject) => {
    client.pending.set(99, { resolve, reject });
  });
  proc.stdout.write(frame({ jsonrpc: "2.0", id: 99, result: { ok: true } }));
  assert.deepStrictEqual(await pending, { ok: true }, "valid frame must resolve cleanly");

  client.rxBuffer = Buffer.from("stale-bytes", "utf8");
  client.docTexts.set("file:///a.zed", "x = 1;");
  client.docVersions.set("file:///a.zed", 3);
  client._rejectAll(new Error("boom"));
  assert.strictEqual(client.rxBuffer.length, 0);
  assert.strictEqual(client.docTexts.size, 0);
  assert.strictEqual(client.docVersions.size, 0);

  // 2. ensureOpen sends didOpen once, skips duplicate when unchanged, and sends didChange on dirty edit.
  const sent2 = [];
  const proc2 = createFakeProc();
  proc2.stdin.on("data", (chunk) => sent2.push(chunk.toString("utf8")));
  const client2 = new ZedLspClient("zedc", {
    workspaceFolders: [{ uri: "file:///ws-a", name: "ws-a" }],
  });
  client2.proc = proc2;
  client2.initialized = true;
  const uri2 = "file:///ws-a/main.zed";
  client2.ensureOpen(uri2, "f() -> int = 1;\n");
  assert.strictEqual(sent2.length, 1);
  assert.ok(sent2[0].includes("textDocument/didOpen"));

  client2.ensureOpen(uri2, "f() -> int = 1;\n");
  assert.strictEqual(sent2.length, 1, "unchanged doc must not re-send didOpen/didChange");

  client2.ensureOpen(uri2, "f() -> int = 2;\n");
  assert.strictEqual(sent2.length, 2, "dirty doc text must sync via didChange");
  assert.ok(sent2[1].includes("textDocument/didChange"));
  assert.ok(sent2[1].includes("f() -> int = 2;"));

  // 3. onDidCloseTextDocument clears stale diagnostics via delete(doc.uri) and deactivate clears all.
  const diagDeleted = [];
  let diagCleared = 0;
  let closeHandler = null;
  const fakeDiagCollection = {
    set() {},
    delete(uri) { diagDeleted.push(uri.toString()); },
    clear() { diagCleared += 1; },
    dispose() {},
  };
  const fakeDoc = {
    uri: { toString: () => "file:///ws-a/closed.zed" },
    languageId: "zed",
    version: 1,
    lineCount: 1,
    getText: () => "x = 1;\n",
    lineAt: () => ({ text: "x = 1;" }),
  };
  const mockVscode = {
    Position: class { constructor(l, c) { this.line = l; this.character = c; } },
    Range: class { constructor(s, e) { this.start = s; this.end = e; } },
    Selection: class { constructor(a, b) { this.anchor = a; this.active = b; this.isEmpty = true; } },
    TextEdit: class {},
    NotebookCellOutput: class {},
    NotebookCellOutputItem: { json: () => ({}), text: () => ({}) },
    workspace: {
      workspaceFolders: [{ uri: { toString: () => "file:///ws-a" }, name: "ws-a" }],
      getConfiguration: () => ({ get: (_k, d) => d }),
      registerNotebookSerializer: () => ({ dispose() {} }),
      onDidOpenTextDocument: () => ({ dispose() {} }),
      onDidChangeTextDocument: () => ({ dispose() {} }),
      onDidSaveTextDocument: () => ({ dispose() {} }),
      onDidCloseTextDocument(cb) { closeHandler = cb; return { dispose() {} }; },
    },
    languages: {
      registerDocumentFormattingEditProvider: () => ({ dispose() {} }),
      createDiagnosticCollection: () => fakeDiagCollection,
    },
    window: { activeTextEditor: null, createTextEditorDecorationType: () => ({ dispose() {} }) },
    notebooks: { createNotebookController: () => ({ dispose() {} }) },
    commands: { registerCommand: () => ({ dispose() {} }) },
  };

  ext.activate({ subscriptions: [] }, mockVscode);
  assert.strictEqual(typeof closeHandler, "function", "close handler must be registered");
  closeHandler(fakeDoc);
  assert.deepStrictEqual(diagDeleted, ["file:///ws-a/closed.zed"]);
  ext.deactivate();
  assert.ok(diagCleared >= 1, "deactivate must clear diagnostic collection");

  // 4. Pull diagnostics (textDocument/diagnostic) compatibility + push-only fallback (-32601).
  const { pullDocumentDiagnostics } = require("../src/lspProviders");
  const pulled = [];
  const pullDiagCol = { set: (u, ds) => pulled.push({ u, ds }) };
  const fakePullClient = {
    async initialize() { return {}; },
    ensureOpen() {},
    async request(method) {
      assert.strictEqual(method, "textDocument/diagnostic");
      return {
        kind: "full",
        items: [{
          range: { start: { line: 0, character: 0 }, end: { line: 0, character: 4 } },
          severity: 1,
          code: "E_TYPE_MISMATCH",
          message: "pull diagnostic test",
        }],
      };
    },
  };
  await pullDocumentDiagnostics(
    mockVscode, pullDiagCol, fakePullClient,
    { uri: { toString: () => "file:///ws-a/pull.zed" }, getText: () => "main() = 1;" }
  );
  assert.strictEqual(pulled.length, 1);
  assert.strictEqual(pulled[0].ds[0].code, "E_TYPE_MISMATCH");

  const fakePushOnlyClient = {
    async initialize() { return {}; },
    ensureOpen() {},
    async request() { throw new Error("LSP error -32601: method not found"); },
  };
  assert.strictEqual(
    await pullDocumentDiagnostics(
      mockVscode, pullDiagCol, fakePushOnlyClient,
      { uri: { toString: () => "file:///ws-a/push.zed" }, getText: () => "main() = 1;" }
    ),
    null
  );

  // 5. Verify new LSP RPC methods (zed/astSearch, didSave) and RP-DAG file watcher notifications.
  const sentBufs = [];
  const proc3 = createFakeProc();
  proc3.stdin.on("data", (chunk) => sentBufs.push(chunk));
  const client3 = new ZedLspClient("zedc", { livePatch: true });
  client3.proc = proc3;
  client3.initialized = true;
  proc3.stdout.on("data", (chunk) => client3._onData(chunk));

  const searchP = client3.astSearch({ pattern: "$lhs + $rhs", kind: "expr" });
  await Promise.resolve();
  const reqMsgs = parseFrames(Buffer.concat(sentBufs)).messages;
  assert.strictEqual(reqMsgs[0].method, "zed/astSearch");
  assert.strictEqual(reqMsgs[0].params.pattern, "$lhs + $rhs");
  proc3.stdout.write(frame({ jsonrpc: "2.0", id: reqMsgs[0].id, result: { matches: [] } }));
  assert.deepStrictEqual(await searchP, { matches: [] });

  sentBufs.length = 0;
  client3.didSave("file:///ws-a/mod.zed", "f() -> int = 1;\n");
  let onChangeCb = null;
  const watchMockVs = {
    workspace: {
      createFileSystemWatcher(glob) {
        assert.strictEqual(glob, ext.WATCH_GLOB);
        return {
          onDidCreate() { return { dispose() {} }; },
          onDidChange(cb) { onChangeCb = cb; return { dispose() {} }; },
          onDidDelete() { return { dispose() {} }; },
          dispose() {},
        };
      },
    },
  };
  const watcher = ext.registerRpDagFileWatcher(watchMockVs, () => client3);
  assert.ok(watcher && typeof onChangeCb === "function");
  onChangeCb({ toString: () => "file:///ws-a/zed.manifest" });
  const watchMsgs = parseFrames(Buffer.concat(sentBufs)).messages;
  assert.strictEqual(watchMsgs[0].method, "textDocument/didSave");
  assert.strictEqual(watchMsgs[1].method, "workspace/didChangeWatchedFiles");
  assert.strictEqual(watchMsgs[1].params.changes[0].uri, "file:///ws-a/zed.manifest");
  assert.strictEqual(watchMsgs[2].method, "zed/rpDagChanged");
  assert.strictEqual(watchMsgs[2].params.uri, "file:///ws-a/zed.manifest");
  watcher.dispose();

  // 6. Verify zedc opt-audit CLI command helper builds flags and picks up active editor target.
  const optArgsWithEditor = await ext.runOptAuditCommand(
    {
      window: {
        activeTextEditor: {
          document: { uri: { fsPath: "/ws/pkg/hot.zed" } },
        },
      },
    },
    "/nonexistent/zedc-opt-audit-bin",
    { func: "hot_loop", maxFallbacks: 2 }
  );
  assert.strictEqual(optArgsWithEditor.ok, false);
  assert.deepStrictEqual(optArgsWithEditor.args, [
    "opt-audit",
    "--func",
    "hot_loop",
    "--max-fallbacks",
    "2",
    "--json",
    "/ws/pkg/hot.zed",
  ]);

  // 7. Nearest zed.manifest walk-up discovery (positive + fail-closed negative controls).
  const checkAllocPath = path.join(repoRoot, "zed/backend/x64_full/check_alloc.zed");
  const x64FullDir = path.join(repoRoot, "zed/backend/x64_full");
  const selfhostDir = path.join(repoRoot, "zed/selfhost");
  const cascadeTestPath = path.join(repoRoot, "zed/selfhost/driver/tests/diag_cascade_report_test.zed");

  if (fs.existsSync(checkAllocPath)) {
    const foundByPath = findNearestManifestRoot(checkAllocPath);
    assert.ok(foundByPath, "must discover zed/backend/x64_full/zed.manifest from check_alloc.zed");
    assert.strictEqual(foundByPath.manifestDir, x64FullDir);
    assert.strictEqual(foundByPath.manifestPath, path.join(x64FullDir, "zed.manifest"));
    assert.strictEqual(foundByPath.rootUri, fsPathToFileUri(x64FullDir));

    const foundByUri = findNearestManifestRoot(fsPathToFileUri(checkAllocPath));
    assert.deepStrictEqual(foundByUri, foundByPath);

    const foundByDoc = findNearestManifestRoot({
      uri: { fsPath: checkAllocPath, toString: () => fsPathToFileUri(checkAllocPath) },
      languageId: "zed",
    });
    assert.deepStrictEqual(foundByDoc, foundByPath);

    const foundDeep = findNearestManifestRoot(cascadeTestPath);
    assert.ok(foundDeep, "must walk up multiple directories to find zed/selfhost/zed.manifest");
    assert.strictEqual(foundDeep.manifestDir, selfhostDir);
    assert.strictEqual(
      findNearestManifestRoot(cascadeTestPath, { maxAscent: 0 }),
      null,
      "bounded maxAscent: 0 must not walk past immediate parent directory"
    );

    // Single-file VS Code open (empty workspaceFolders) resolves manifest root automatically.
    const singleFileFolders = ext.resolveWorkspaceFolders(
      { workspace: { workspaceFolders: [], textDocuments: [] } },
      { uri: { fsPath: checkAllocPath, toString: () => fsPathToFileUri(checkAllocPath) }, languageId: "zed" }
    );
    assert.strictEqual(singleFileFolders.length, 1);
    assert.strictEqual(singleFileFolders[0].uri, fsPathToFileUri(x64FullDir));

    // Monorepo open keeps workspace root first AND appends nested package manifest root.
    const monoFolders = ext.resolveWorkspaceFolders(
      {
        workspace: {
          workspaceFolders: [{ uri: { toString: () => fsPathToFileUri(repoRoot) }, name: "repo" }],
          textDocuments: [],
        },
      },
      { uri: { fsPath: checkAllocPath, toString: () => fsPathToFileUri(checkAllocPath) }, languageId: "zed" }
    );
    assert.strictEqual(monoFolders.length, 2);
    assert.strictEqual(monoFolders[0].uri, fsPathToFileUri(repoRoot));
    assert.strictEqual(monoFolders[1].uri, fsPathToFileUri(x64FullDir));

    // Opening a second nested package after initialize emits workspace/didChangeWorkspaceFolders once.
    const wfBufs = [];
    const wfProc = createFakeProc();
    wfProc.stdin.on("data", (chunk) => wfBufs.push(chunk));
    const wfClient = new ZedLspClient("zedc", {
      rootUri: fsPathToFileUri(repoRoot),
      workspaceFolders: [{ uri: fsPathToFileUri(repoRoot), name: "repo" }],
    });
    wfClient.proc = wfProc;
    wfProc.stdout.on("data", (chunk) => wfClient._onData(chunk));
    const wfInitP = wfClient.initialize();
    const wfInitMsg = parseFrames(Buffer.concat(wfBufs)).messages[0];
    // Add x64_full while initialize is in flight; must flush immediately after initialized.
    wfClient.ensureManifestRootForUri(fsPathToFileUri(checkAllocPath));
    wfProc.stdout.write(frame({ jsonrpc: "2.0", id: wfInitMsg.id, result: { capabilities: {} } }));
    await wfInitP;
    const afterInitMsgs = parseFrames(Buffer.concat(wfBufs)).messages;
    const flushedChange = afterInitMsgs.find((m) => m.method === "workspace/didChangeWorkspaceFolders");
    assert.ok(flushedChange, "in-flight manifest root must flush after initialized");
    assert.strictEqual(flushedChange.params.event.added[0].uri, fsPathToFileUri(x64FullDir));

    wfBufs.length = 0;
    const cascadePath = path.join(repoRoot, "zed/selfhost/driver/diag_cascade.zed");
    const bridgePath = path.join(repoRoot, "zed/selfhost/driver/diag_bridge.zed");
    wfClient.didOpen(fsPathToFileUri(cascadePath), "f() -> int = 1;\n");
    wfClient.didOpen(fsPathToFileUri(bridgePath), "g() -> int = 2;\n");
    const postMsgs = parseFrames(Buffer.concat(wfBufs)).messages;
    const wfChanges = postMsgs.filter((m) => m.method === "workspace/didChangeWorkspaceFolders");
    assert.strictEqual(wfChanges.length, 1, "same manifest package must not re-emit duplicate folder change");
    assert.strictEqual(wfChanges[0].params.event.added[0].uri, fsPathToFileUri(selfhostDir));
  }

  // Negative controls: no manifest, directory named zed.manifest, non-file URI, NUL path.
  assert.strictEqual(findNearestManifestRoot("untitled:scratch.zed"), null);
  assert.strictEqual(findNearestManifestRoot("https://example.com/a.zed"), null);
  assert.strictEqual(fileUriToFsPath("file:///tmp/bad%00.zed"), null);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "zed-vscode-manifest-neg-"));
  try {
    const nested = path.join(tmpDir, "pkg", "sub");
    fs.mkdirSync(nested, { recursive: true });
    // Directory named zed.manifest must be rejected fail-closed (not a regular file).
    fs.mkdirSync(path.join(tmpDir, "pkg", "zed.manifest"));
    const orphanFile = path.join(nested, "orphan.zed");
    fs.writeFileSync(orphanFile, "main() -> int = 0;\n", "utf8");
    assert.strictEqual(findNearestManifestRoot(orphanFile), null);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  // 8. Live zedc lsp check on zed/backend/x64_full/check_alloc.zed (zero false errors + IrFunc hover/def
  //    + fail-closed negative control on broken symbol).
  let hasZedc = false;
  try {
    execFileSync("zedc", ["--version"], { stdio: "ignore" });
    hasZedc = true;
  } catch (_) {
    hasZedc = false;
  }
  if (hasZedc && fs.existsSync(checkAllocPath)) {
    const srcText = fs.readFileSync(checkAllocPath, "utf8");
    const checkAllocUri = fsPathToFileUri(checkAllocPath);
    const liveFolders = ext.resolveWorkspaceFolders(
      { workspace: { workspaceFolders: [], textDocuments: [] } },
      { uri: { fsPath: checkAllocPath, toString: () => checkAllocUri }, languageId: "zed" }
    );
    assert.strictEqual(liveFolders[0].uri, fsPathToFileUri(x64FullDir));

    const liveClient = new ZedLspClient("zedc", {
      rootUri: liveFolders[0].uri,
      workspaceFolders: liveFolders,
      cwd: x64FullDir,
    });
    const pushed = [];
    liveClient.onNotification("textDocument/publishDiagnostics", (p) => pushed.push(p));
    await liveClient.initialize();
    liveClient.didOpen(checkAllocUri, srcText);
    const pullOk = await liveClient.request("textDocument/diagnostic", {
      textDocument: { uri: checkAllocUri },
    });
    assert.strictEqual(
      pullOk.items.length,
      0,
      `check_alloc.zed must have 0 diagnostics via zedc lsp, got: ${JSON.stringify(pullOk.items)}`
    );
    const lines = srcText.split("\n");
    const irLine = lines.findIndex((l) => l.includes("vreg_eq_loc(fn: IrFunc"));
    assert.ok(irLine >= 0, "expected IrFunc signature line in check_alloc.zed");
    const irCol = lines[irLine].indexOf("IrFunc");
    const hov = await liveClient.hover(checkAllocUri, irLine, irCol, srcText);
    assert.ok(
      hov && hov.contents && String(hov.contents.value || hov.contents).includes("IrFunc"),
      "hover on IrFunc must resolve imported struct IrFunc"
    );
    const def = await liveClient.definition(checkAllocUri, irLine, irCol, srcText);
    const defUri = Array.isArray(def) ? def[0] && def[0].uri : def && def.uri;
    assert.ok(
      typeof defUri === "string" && defUri.endsWith("/zed/backend/x64_full/ir.zed"),
      `definition of IrFunc must resolve to ir.zed, got: ${String(defUri)}`
    );
    assert.ok(
      pushed.some((p) => p.uri === checkAllocUri && p.diagnostics.length === 0),
      "publishDiagnostics must report 0 diagnostics for check_alloc.zed"
    );

    // Negative control: corrupt IrFunc to MissingIrFuncSymbol -> must fail closed with 1 root error only.
    const brokenText = srcText.replace("vreg_eq_loc(fn: IrFunc", "vreg_eq_loc(fn: MissingIrFuncSymbol");
    liveClient.didChange(checkAllocUri, 2, brokenText);
    const pullBroken = await liveClient.request("textDocument/diagnostic", {
      textDocument: { uri: checkAllocUri },
    });
    assert.strictEqual(
      pullBroken.items.length,
      1,
      `broken IrFunc must yield 1 root error (no cascades), got: ${JSON.stringify(pullBroken.items)}`
    );
    assert.strictEqual(pullBroken.items[0].code, "E_RES_UNRESOLVED");
    assert.ok(pullBroken.items[0].message.includes("MissingIrFuncSymbol"));
    await liveClient.shutdownAndExit();
  }

  completedAll = true;
  console.log("audit_regressions.test.js: PASS");
})().catch((err) => {
  console.error(err);
  process.exit(1);
});
