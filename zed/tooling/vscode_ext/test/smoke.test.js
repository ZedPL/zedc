"use strict";

const assert = require("assert");
const fs = require("fs");
const path = require("path");

const extRoot = path.resolve(__dirname, "..");
const pkgPath = path.join(extRoot, "package.json");
const pkg = JSON.parse(fs.readFileSync(pkgPath, "utf8"));

// 1. Verify every declared entrypoint & resource in package.json exists on disk.
const mainPath = path.resolve(extRoot, pkg.main);
assert.ok(fs.existsSync(mainPath), `Missing main entrypoint: ${pkg.main}`);

const grammarPath = path.resolve(extRoot, pkg.contributes.grammars[0].path);
assert.ok(fs.existsSync(grammarPath), `Missing TextMate grammar: ${grammarPath}`);
const grammar = JSON.parse(fs.readFileSync(grammarPath, "utf8"));
assert.strictEqual(grammar.scopeName, "source.zed");

const snippetsPath = path.resolve(extRoot, pkg.contributes.snippets[0].path);
assert.ok(fs.existsSync(snippetsPath), `Missing snippets file: ${snippetsPath}`);
const snippets = JSON.parse(fs.readFileSync(snippetsPath, "utf8"));
assert.ok(Object.keys(snippets).length >= 8, "Expected >= 8 Zed snippets");

const rendererEntry = pkg.contributes.notebookRenderer[0].entrypoint;
const rendererPath = path.resolve(extRoot, rendererEntry);
assert.ok(fs.existsSync(rendererPath), `Missing notebook renderer: ${rendererEntry}`);

const { pathToFileURL } = require("url");
const ext = require(mainPath);

// 2. Verify all 10 contributed commands + activation hooks via a headless mock VS Code host.
function createMockVscode(initialText) {
  const registeredCommands = new Map();
  const registeredSerializers = new Map();
  const registeredFormatters = [];
  let openedNotebooks = 0;

  class Position {
    constructor(line, character) { this.line = line; this.character = character; }
  }
  class Range {
    constructor(start, end) { this.start = start; this.end = end; }
  }
  class Selection {
    constructor(anchor, active) {
      this.anchor = anchor;
      this.active = active;
      this.isEmpty = anchor.line === active.line && anchor.character === active.character;
    }
  }
  class TextEdit {
    constructor(range, newText) { this.range = range; this.newText = newText; }
  }
  class NotebookCellOutput {
    constructor(items) { this.items = items; }
  }
  const NotebookCellOutputItem = {
    json(value, mime) { return { mime, data: value }; },
    text(value, mime) { return { mime: mime || "text/plain", data: value }; },
  };

  let docText = initialText;
  const mockDoc = {
    uri: { toString: () => "file:///demo.zed" },
    languageId: "zed",
    version: 1,
    get lineCount() { return docText.split("\n").length; },
    getText() { return docText; },
    lineAt(idx) { return { text: docText.split("\n")[idx] || "" }; },
  };
  const mockEditor = {
    document: mockDoc,
    selection: new Selection(new Position(2, 0), new Position(2, 0)),
    selections: [new Selection(new Position(2, 0), new Position(2, 0))],
    decorations: [],
    setDecorations(_type, decs) { this.decorations = decs; },
    async edit(cb) {
      cb({ replace(_range, nextText) { docText = nextText; mockDoc.version += 1; } });
      return true;
    },
  };

  return {
    Position, Range, Selection, TextEdit, NotebookCellOutput, NotebookCellOutputItem,
    registeredCommands, registeredSerializers, registeredFormatters, mockEditor,
    get openedNotebooks() { return openedNotebooks; },
    workspace: {
      getConfiguration() { return { get(_k, defVal) { return defVal; } }; },
      registerNotebookSerializer(type, serializer) {
        registeredSerializers.set(type, serializer);
        return { dispose() {} };
      },
      async openNotebookDocument(type, content) {
        openedNotebooks += 1;
        return { notebookType: type, content, uri: { toString: () => "untitled:sketch.znb" } };
      },
      onDidOpenTextDocument() { return { dispose() {} }; },
      onDidCloseTextDocument() { return { dispose() {} }; },
      onDidChangeTextDocument() { return { dispose() {} }; },
      onDidSaveTextDocument() { return { dispose() {} }; },
    },
    languages: {
      registerDocumentFormattingEditProvider(lang, provider) {
        registeredFormatters.push({ lang, provider });
        return { dispose() {} };
      },
    },
    window: {
      activeTextEditor: mockEditor,
      createTextEditorDecorationType() { return { dispose() {} }; },
      async showNotebookDocument(doc) { return doc; },
    },
    notebooks: {
      createNotebookController(id, notebookType, label) {
        return {
          id, notebookType, label,
          createNotebookCellExecution() {
            return { executionOrder: 0, start() {}, replaceOutput() {}, end() {} };
          },
          dispose() {},
        };
      },
    },
    commands: {
      registerCommand(id, handler) {
        registeredCommands.set(id, handler);
        return { dispose() {} };
      },
    },
  };
}

const sampleZed = [
  "inc(x: int) -> int = x + 1",
  "test { 1 -> 2, }",
  "//> inc(41)",
  "a = 10;",
  "b = a + 5;",
  "c = b * 2;",
].join("\n");

const mockVs = createMockVscode(sampleZed);
const ctx = { subscriptions: [] };
const activated = ext.activate(ctx, mockVs);
assert.ok(activated, "activate() must return extension handles under VS Code host");
assert.ok(ctx.subscriptions.length >= 13, "activate() must register disposables");

for (const cmd of pkg.contributes.commands) {
  assert.ok(
    mockVs.registeredCommands.has(cmd.command),
    `Command from package.json not registered in activate(): ${cmd.command}`
  );
}
assert.strictEqual(mockVs.registeredCommands.size, pkg.contributes.commands.length);
assert.strictEqual(pkg.contributes.commands.length, 10);
assert.ok(mockVs.registeredCommands.has("zed.opt.audit"));
assert.ok(ext.COMMAND_IDS.includes("zed.opt.audit"));
assert.ok(mockVs.registeredSerializers.has("zed-sketchbook-notebook"));
assert.strictEqual(mockVs.registeredFormatters.length, 1);

// 3. Test DAG margin layout, cone folding, rank-sensitive drag validation, and watch probes.
assert.strictEqual(mockVs.registeredCommands.get("zed.dagMargin.toggle")(), false);
assert.strictEqual(mockVs.registeredCommands.get("zed.dagMargin.toggle")(), true);

const graph = ext.extractLineDependencyGraph(sampleZed);
const layout = ext.computeDagMarginLayout(graph);
assert.strictEqual(layout.ok, true);
assert.ok(layout.maxLanes >= 1);

const cone = ext.selectDependencyCone(graph, 4);
assert.strictEqual(cone.ok, true);
assert.strictEqual(cone.inCone[3], true);
assert.strictEqual(cone.inCone[4], true);
assert.strictEqual(cone.inCone[5], true);
assert.strictEqual(ext.canDragLine(graph, 3, 4).allowed, false);
assert.strictEqual(ext.canDragLine(graph, 5, 3).allowed, false);

const probes = ext.parseWatchProbes(sampleZed);
assert.deepStrictEqual(
  probes.map((p) => ({ line: p.line, expr: p.expr })),
  [{ line: 2, expr: "inc(41)" }]
);
assert.strictEqual(ext.isCommentLineText("//> inc(41)"), false);
assert.strictEqual(ext.formatWatchProbeInlay("inc(41)", "42"), "//> inc(41) => 42");
const promoted = ext.promoteWatchProbeToTest(sampleZed, 2, "42");
assert.strictEqual(promoted.ok, true);
assert.strictEqual(promoted.targetFn, "inc");
assert.ok(promoted.updatedSource.includes("41 -> 42"));

// 4. Test `.znb` serializer, reactive topological notebook execution, early cutoff, and cycles.
const serializer = new ext.ZnbSerializer();
const rawZnb = serializer.serializeNotebook({
  cells: [
    { kind: 2, value: "x = 10;", metadata: { cellId: 0, deps: [], stratum: "Static" } },
    { kind: 2, value: "y = x + 32;", metadata: { cellId: 1, deps: [0], stratum: "WaveReactive" } },
  ],
});
const roundTrip = serializer.deserializeNotebook(rawZnb);
assert.strictEqual(roundTrip.cells.length, 2);
assert.deepStrictEqual(roundTrip.cells[1].metadata.deps, [0]);
assert.throws(() => serializer.deserializeNotebook('{"format":"bad","cells":[]}'));

const cyc = ext.topoSortCells([{ id: 0, deps: [1] }, { id: 1, deps: [0] }]);
assert.strictEqual(cyc.ok, false);
assert.strictEqual(cyc.err, "#cellCycle");

// 5. Test live-doc prose invariance and `{@eval}` sync.
const docA = "Intro prose.\n```zed\nf(x: int) -> int = x + 1;\n```\nValue: {@eval f(41)}\n";
const docB = "Updated prose!\n```zed\nf(x: int) -> int = x + 1;\n```\nValue: {@eval f(41)}\n";
const syncA = ext.syncLiveDocument(docA, () => "42");
const syncB = ext.syncLiveDocument(docB, () => "42");
assert.strictEqual(syncA.zirDigest, syncB.zirDigest);
assert.strictEqual(syncA.syncedEvals, 1);
assert.strictEqual(syncA.staleRemaining, 0);
assert.ok(syncA.updatedText.includes("/* = 42 */"));

// 6. Test LSP notification routing & MCP JSON-line framing.
const lsp = new ext.ZedLspClient("zedc");
let seenMargin = null;
lsp.onNotification("zed/dagMargin", (params) => { seenMargin = params; });
const notif = ext.buildDagMarginNotification("file:///a.zed", 3, layout);
lsp._onData(ext.frameMessage(notif));
assert.ok(seenMargin && seenMargin.uri === "file:///a.zed" && seenMargin.revision === 3);

const mcpLines = ext.parseJsonLines('{"jsonrpc":"2.0","id":1,"result":{"ok":true}}\n{"partial":');
assert.strictEqual(mcpLines.messages.length, 1);
assert.strictEqual(mcpLines.remainder, '{"partial":');

// 7 & 8. Test ESM notebook renderer (`./out/renderer.mjs`) + async notebook controller + deactivate().
(async () => {
  const renderer = await import(pathToFileURL(rendererPath).href);
  const rend = renderer.activate();
  const el1 = { textContent: "" };
  rend.renderOutputItem(
    {
      mime: "application/vnd.zed.sketchbook+json",
      json: () => ({ cellId: 1, stratum: "WaveReactive", value: "42", digest: "abcd1234", earlyCutoff: true }),
    },
    el1
  );
  assert.ok(el1.textContent.includes("Cell #1") && el1.textContent.includes("42"));

  const el2 = { textContent: "" };
  rend.renderOutputItem(
    {
      mime: "application/vnd.zed.dag-margin+json",
      json: () => ({ numLines: 3, maxLanes: 2, lineStrata: [0, 1, 2], lineDirty: [false, true, false] }),
    },
    el2
  );
  assert.ok(el2.textContent.startsWith("<svg") && el2.textContent.includes("L3"));
  const opened = await mockVs.registeredCommands.get("zed.sketchbook.open")();
  assert.ok(opened && mockVs.openedNotebooks === 1);

  const nbCtrl = new ext.SketchbookNotebookController(mockVs, {
    evaluator: async (code) => ({ status: "ok", output: `eval(${code.trim()})` }),
  });
  const cells = [
    { value: "b = a + 1;", metadata: { cellId: 0, deps: [1], stratum: "WaveReactive" } },
    { value: "a = 41;", metadata: { cellId: 1, deps: [], stratum: "Static" } },
  ];
  const run1 = await nbCtrl.executeCells(cells, { uri: { toString: () => "file:///s.znb" } });
  assert.strictEqual(run1.ok, true);
  assert.deepStrictEqual(run1.results.map((r) => r.cellId), [1, 0]);
  assert.strictEqual(run1.results[0].earlyCutoff, false);

  const run2 = await nbCtrl.executeCells(cells, { uri: { toString: () => "file:///s.znb" } });
  assert.strictEqual(run2.ok, true);
  assert.strictEqual(run2.results[0].earlyCutoff, true);
  assert.strictEqual(run2.results[1].earlyCutoff, true);

  nbCtrl.evaluator = async () => ({ msg_type: "execute_reply", status: "error", error: "unknown identifier" });
  const failed = await nbCtrl.executeCells([cells[1]], { uri: { toString: () => "file:///s.znb" } });
  assert.strictEqual(failed.results[0].error, "unknown identifier");
  assert.strictEqual(failed.results[0].earlyCutoff, false);
  assert.strictEqual(failed.ok, false);
  nbCtrl.dispose();

  // A kernel can exit in the middle of a reply; a new child starts a fresh stream.
  const { ZedKernelClient } = require("../src/notebookController");
  const fixtureDir = fs.mkdtempSync(path.join(require("os").tmpdir(), "zed-kernel-"));
  const originalDir = process.cwd();
  try {
    fs.writeFileSync(path.join(fixtureDir, "kernel"), `
      process.stdin.once("data", (chunk) => {
        const request = JSON.parse(chunk.toString());
        process.stdout.write(request.code === "partial" ? '{"value":' : '{"value":"fresh"}\\n');
        process.stdin.destroy();
      });
    `);
    process.chdir(fixtureDir);
    const kernel = new ZedKernelClient(process.execPath);
    await assert.rejects(kernel.execute("partial"), /kernel exited/);
    assert.deepStrictEqual(await kernel.execute("complete"), { value: "fresh" });
  } finally {
    process.chdir(originalDir);
    fs.rmSync(fixtureDir, { recursive: true, force: true });
  }
  await ext.deactivate();

  // 9. Verify standard LSP providers (hover, definition, completion, diagnostics).
  const providers = require("../src/lspProviders");
  const regSubs = [];
  const diagMap = new Map();
  let hoverProv = null;
  let defProv = null;
  let compProv = null;
  const mockLspVs = {
    Position: mockVs.Position,
    Range: mockVs.Range,
    DiagnosticSeverity: { Error: 0, Warning: 1, Information: 2, Hint: 3 },
    Uri: { parse: (s) => s },
    languages: {
      createDiagnosticCollection: () => ({ set: (u, ds) => diagMap.set(u, ds), dispose() {} }),
      registerHoverProvider: (_lang, p) => { hoverProv = p; return { dispose() {} }; },
      registerDefinitionProvider: (_lang, p) => { defProv = p; return { dispose() {} }; },
      registerCompletionItemProvider: (_lang, p) => { compProv = p; return { dispose() {} }; },
    },
  };
  const stubClient = {
    hover: async () => ({ contents: { value: "inc: int -> int" } }),
    definition: async () => ({ uri: "file:///a.zed", range: { start: { line: 0, character: 0 }, end: { line: 0, character: 3 } } }),
    completion: async () => ({ items: [{ label: "inc", kind: 3, detail: "int -> int", insertText: "inc($1)", sortText: "00000", documentation: { kind: "markdown", value: "Increment" } }] }),
  };
  const dcoll = providers.registerLspLanguageProviders(mockLspVs, { subscriptions: regSubs }, () => stubClient);
  assert.ok(dcoll && hoverProv && defProv && compProv);
  assert.strictEqual((await hoverProv.provideHover(mockVs.mockEditor.document, new mockVs.Position(0, 1))).contents, "inc: int -> int");
  assert.strictEqual((await defProv.provideDefinition(mockVs.mockEditor.document, new mockVs.Position(0, 1))).length, 1);
  const compItems = await compProv.provideCompletionItems(mockVs.mockEditor.document, new mockVs.Position(0, 1));
  assert.strictEqual(compItems[0].label, "inc");
  assert.strictEqual(compItems[0].insertText, "inc($1)");
  assert.strictEqual(compItems[0].sortText, "00000");
  assert.strictEqual(compItems[0].documentation, "Increment");
  assert.strictEqual(providers.mapCompletionKind({ CompletionItem: class {} }, 3), 2);
  providers.applyPublishedDiagnostics(mockLspVs, dcoll, {
    uri: "file:///a.zed",
    diagnostics: [{ range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } }, message: "E_TEST", severity: 1 }],
  });
  assert.strictEqual(diagMap.get("file:///a.zed").length, 1);

  // 10. Verify Marketplace metadata (synchronized with version_info.zed, zedpl, clean branding) & TextMate grammar rules.
  const repoRoot = path.resolve(extRoot, "../../..");
  const verInfoSrc = fs.readFileSync(path.join(repoRoot, "zed/selfhost/zedc/version_info.zed"), "utf8");
  const verMatch = verInfoSrc.match(/ZED_TOOL_VERSION\s*:\s*Utf8String\s*=\s*"([^"]+)"/);
  assert.ok(verMatch, "Could not find ZED_TOOL_VERSION in zed/selfhost/zedc/version_info.zed");
  const expectedVer = verMatch[1];
  const tmPkg = JSON.parse(fs.readFileSync(path.join(repoRoot, "editors/textmate/package.json"), "utf8"));
  assert.strictEqual(pkg.version, expectedVer, "VS Code extension version must match ZED_TOOL_VERSION");
  assert.strictEqual(tmPkg.version, expectedVer, "editors/textmate version must match ZED_TOOL_VERSION");
  assert.notStrictEqual(pkg.version, "0.1.0", "extension version must never regress to 0.1.0");
  assert.strictEqual(pkg.publisher, "zedpl");
  assert.strictEqual(pkg.name, "zed-language-server");
  assert.strictEqual(pkg.repository.url, "https://github.com/ZedPL/zedc.git");
  assert.strictEqual(pkg.homepage, "https://zedpl.org/");
  assert.strictEqual(pkg.bugs.url, "https://github.com/ZedPL/zedc/issues");
  assert.ok(fs.existsSync(path.join(extRoot, pkg.icon)), "extension icon missing");

  const forbiddenBrand = new RegExp("zed" + "lang", "i");
  for (const rel of [
    "package.json",
    "README.md",
    "CHANGELOG.md",
    "language-configuration.json",
    "syntaxes/zed.tmLanguage.json",
    "snippets/zed.json",
  ]) {
    const raw = fs.readFileSync(path.join(extRoot, rel), "utf8");
    assert.strictEqual(forbiddenBrand.test(raw), false, `deprecated branding in ${rel}`);
    assert.strictEqual(/\bcrates?\b/i.test(raw), false, `use 'packages' instead of 'crates' in ${rel}`);
  }

  const firstLineRe = new RegExp(pkg.contributes.languages[0].firstLine);
  for (const shebang of [
    "#!/usr/bin/env zedc",
    "#!/usr/bin/env zedc-cross",
    "#!/usr/bin/env zedi",
    "#!/usr/bin/env zedsh",
    "#!/usr/bin/env zed",
  ]) {
    assert.ok(firstLineRe.test(shebang), `firstLine must match ${shebang}`);
  }
  assert.strictEqual(firstLineRe.test("#!/usr/bin/env python3"), false, "firstLine must reject python3");

  const docRe = new RegExp(grammar.repository["doc-comment"].match);
  assert.ok(docRe.test("/// item doc"), "/// must match doc-comment");
  assert.ok(docRe.test("//! module doc"), "//! must match doc-comment");
  assert.strictEqual(docRe.test("//// not doc"), false, "//// must not match doc-comment");

  const sentinelRule = grammar.repository.annotations.patterns[0];
  const sentinelRe = new RegExp(sentinelRule.match);
  assert.ok(sentinelRe.test("@sentinel"), "@sentinel must match dedicated rule");
  assert.ok(sentinelRe.test("xs[i] else #outOfBounds -> @sentinel -1"), "single-ended @sentinel must match");
  assert.ok(
    sentinelRe.test("xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel MAX"),
    "double-ended @sentinel must match"
  );
  assert.strictEqual(sentinelRule.name, "storage.modifier.annotation.sentinel.zed");

  const slotRules = grammar.repository["ast-match-slots"].patterns;
  assert.ok(new RegExp(slotRules[0].match).test("${tag:atom}"), "${tag:atom} must match braced AST slot");
  assert.ok(new RegExp(slotRules[0].match).test("${opt:with_opt}"), "${opt:with_opt} must match braced AST slot");
  assert.ok(new RegExp(slotRules[1].match).test("$var:expr"), "$var:expr must match typed AST slot");
  assert.ok(new RegExp(slotRules[2].match).test("$...xs"), "$...xs must match variadic AST slot");

  const withPropRule = grammar.repository["position-sensitive-keywords"].patterns[1];
  const withPropRe = new RegExp(withPropRule.match);
  const withCwdMatch = withPropRe.exec('`grep`["-n", "pat"] with cwd: "/tmp", stderr: #drop');
  assert.ok(withCwdMatch && withCwdMatch[1] === "with" && withCwdMatch[2] === "cwd", "with prop: val must match");
  const withStderrMatch = withPropRe.exec("with stderr: #drop");
  assert.ok(withStderrMatch && withStderrMatch[2] === "stderr", "with stderr: #drop must match");

  const storageRule = grammar.repository.keywords.patterns.find((p) => p.name === "storage.modifier.zed");
  assert.ok(new RegExp(storageRule.match).test("local"), "local must match storage.modifier.zed");
  assert.strictEqual(new RegExp(storageRule.match).test("pub"), false, "pub is not a Zed keyword");
  for (const kwRule of grammar.repository.keywords.patterns) {
    assert.strictEqual(new RegExp(kwRule.match).test("pub"), false, "pub must not match any #keywords rule");
  }

  const controlRule = grammar.repository.keywords.patterns.find((p) => p.name === "keyword.control.zed");
  const atomRe = new RegExp(grammar.repository.atoms.patterns[2].match);
  const arrowRule = grammar.repository.operators.patterns.find((p) => p.name === "keyword.operator.arrow.zed");
  const elseAtomRewrite = "user = users[uid] else #notFound -> #userNotFound;";
  assert.ok(new RegExp(controlRule.match).test(elseAtomRewrite), "else in else #atom -> ... must match");
  assert.ok(atomRe.test("#outOfBounds") && atomRe.test("#domainAtom"), "#atom must match");
  assert.deepStrictEqual(
    elseAtomRewrite.match(new RegExp(atomRe.source, "g")),
    ["#notFound", "#userNotFound"],
    "else #atom -> #domainAtom must capture both atoms"
  );
  assert.ok(new RegExp(arrowRule.match).test(elseAtomRewrite), "-> in else #atom -> ... must match");
  const metaRe = new RegExp(grammar.repository["meta-reads"].match);
  assert.ok(metaRe.test("::len") && metaRe.test("::Module"), ":: module/meta path must match");

  const optArgs = ext.buildOptAuditArgs("pkg/main.zed", {
    pass: "simd_vec",
    func: "hot_loop",
    maxFallbacks: 4,
    hotLimit: 5,
    strict: true,
  });
  assert.deepStrictEqual(optArgs, [
    "opt-audit",
    "--pass",
    "simd_vec",
    "--func",
    "hot_loop",
    "--max-fallbacks",
    "4",
    "--hot-limit",
    "5",
    "--strict",
    "--json",
    "pkg/main.zed",
  ]);
  const optRes = await ext.runOptAuditCommand(mockVs, "/nonexistent/zedc-missing-bin", {
    pass: "simd_vec",
    strict: true,
  });
  assert.strictEqual(optRes.ok, false);
  assert.deepStrictEqual(optRes.args, ["opt-audit", "--pass", "simd_vec", "--strict", "--json"]);

  const opNames = grammar.repository.operators.patterns.map((p) => p.match);
  assert.ok(opNames.indexOf("<->") !== -1 && opNames.indexOf("<->") < opNames.indexOf("<-"));
  assert.ok(opNames.includes("\\|>"), "|> pipe operator must exist");
  assert.ok(grammar.repository["shell-commands"], "backtick shell-commands rule must exist");

  const primRe = new RegExp(grammar.repository.types.patterns[0].match);
  for (const ty of [
    "int", "rat", "bool", "char32", "t1_58",
    "f16", "bf16", "f32", "f64", "f128", "tf32",
    "f8e4m3", "f8e4m3fn", "f8e4m3fnuz", "f8e5m2", "bf8", "f8e5m2fnuz",
    "f6e2m3", "f6e3m2", "f4e2m1", "f8e8m0", "e8m0",
    "i1", "u1", "i4", "u4", "i7", "u7", "i8", "u8", "i12", "u24", "i64", "u64", "i128", "u128",
  ]) {
    assert.ok(primRe.test(ty), `primitive type must match: ${ty}`);
  }
  for (const bad of ["i0", "u0", "i129", "u129", "f80", "f256"]) {
    assert.strictEqual(primRe.test(bad), false, `invalid primitive type must not match: ${bad}`);
  }

  // 11. Verify activationEvents, already-open doc sync, rootUri forwarding, ENOENT warning, hover/def text.
  assert.ok(pkg.activationEvents.includes("onLanguage:zed"));
  assert.ok(pkg.activationEvents.includes("onNotebook:zed-sketchbook-notebook"));
  const sentFrames = [];
  const fakeChild = new (require("events").EventEmitter)();
  fakeChild.stdin = { write(buf) { sentFrames.push(buf); }, end() {}, on() {} };
  fakeChild.stdout = new (require("events").EventEmitter)();
  fakeChild.kill = () => {};
  const warnings = [];
  const missingVs = createMockVscode(sampleZed);
  missingVs.workspace.workspaceFolders = [{ uri: { toString: () => "file:///ws/proj" } }];
  missingVs.workspace.textDocuments = [missingVs.mockEditor.document];
  missingVs.workspace.getConfiguration = () => ({
    get(k, defVal) { return k === "lsp.path" ? "/nonexistent/zedc-missing-bin" : defVal; },
  });
  missingVs.window.showWarningMessage = (msg) => { warnings.push(msg); };
  const actMissing = ext.activate({ subscriptions: [] }, missingVs);
  const clientMissing = actMissing.getClient();
  assert.strictEqual(clientMissing.rootUri, "file:///ws/proj");
  assert.ok(clientMissing.openDocs.has("file:///demo.zed"));
  await new Promise((r) => setTimeout(r, 120));
  assert.strictEqual(warnings.length, 1, "ENOENT must surface one-time warning");
  assert.ok(warnings[0].includes("zedc-missing-bin"));
  const optCmdRes = await missingVs.registeredCommands.get("zed.opt.audit")({
    pass: "simd_vec",
    strict: true,
  });
  assert.strictEqual(optCmdRes.ok, false);
  assert.deepStrictEqual(optCmdRes.args, ["opt-audit", "--pass", "simd_vec", "--strict", "--json"]);
  await ext.deactivate();

  const wireClient = new ext.ZedLspClient("zedc", { rootUri: "file:///ws/root" });
  wireClient.proc = fakeChild;
  const initP = wireClient.initialize();
  const initMsg = ext.parseFrames(Buffer.concat(sentFrames)).messages[0];
  assert.strictEqual(initMsg.method, "initialize");
  assert.strictEqual(initMsg.params.rootUri, "file:///ws/root");
  assert.strictEqual(initMsg.params.capabilities.experimental.zed.astSearch, true);
  assert.strictEqual(initMsg.params.capabilities.experimental.zed.rpDagWatcher, true);
  wireClient._onData(ext.frameMessage({ jsonrpc: "2.0", id: initMsg.id, result: { capabilities: {} } }));
  await initP;
  sentFrames.length = 0;
  const hovP = wireClient.hover("file:///ws/root/a.zed", 0, 1, "f() -> int = 1;");
  await Promise.resolve();
  const msgsAfterHov = ext.parseFrames(Buffer.concat(sentFrames)).messages;
  assert.strictEqual(msgsAfterHov[0].method, "textDocument/didOpen");
  assert.strictEqual(msgsAfterHov[1].method, "textDocument/hover");
  wireClient._onData(ext.frameMessage({ jsonrpc: "2.0", id: msgsAfterHov[1].id, result: { contents: { value: "f: () -> int" } } }));
  assert.strictEqual((await hovP).contents.value, "f: () -> int");
  sentFrames.length = 0;
  const defP = wireClient.definition("file:///ws/root/a.zed", 0, 1, "f() -> int = 1;");
  await Promise.resolve();
  const msgsAfterDef = ext.parseFrames(Buffer.concat(sentFrames)).messages;
  assert.strictEqual(msgsAfterDef.length, 1, "already-open doc must not re-send didOpen");
  assert.strictEqual(msgsAfterDef[0].method, "textDocument/definition");
  wireClient._onData(ext.frameMessage({ jsonrpc: "2.0", id: msgsAfterDef[0].id, result: { uri: "file:///ws/root/b.zed", range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } } } }));
  assert.strictEqual((await defP).uri, "file:///ws/root/b.zed");

  console.log("VSCODE_EXT_SMOKE_OK");
})().catch((err) => {
  console.error(err);
  process.exit(1);
});
