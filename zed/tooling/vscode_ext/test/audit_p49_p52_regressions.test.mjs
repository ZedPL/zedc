import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import test from "node:test";
import { createRequire } from "node:module";
import { fileURLToPath, pathToFileURL } from "node:url";

const require = createRequire(import.meta.url);
const here = path.dirname(fileURLToPath(import.meta.url));
const extRoot = path.resolve(here, "..");
const repoRoot = path.resolve(extRoot, "../../..");
const pkg = JSON.parse(fs.readFileSync(path.join(extRoot, "package.json"), "utf8"));
const ext = require(path.join(extRoot, "src/extension.js"));

// ============================================================================
// P49: promoteWatchProbeToTest valid Zed placement, single-line test blocks,
//      non-call rejection, and EOL preservation.
// ============================================================================
test("P49: promoteWatchProbeToTest attaches inline test block to function body (never free-standing)", () => {
  const src = "sq(x: int) -> int = x * x;\n//> sq(7)\n";
  const promoted = ext.promoteWatchProbeToTest(src, 1, "49");
  assert.equal(promoted.ok, true);
  assert.equal(promoted.targetFn, "sq");
  assert.equal(
    promoted.updatedSource.trim(),
    "sq(x: int) -> int = x * x test { 7 -> 49, }",
    `expected inline test block before '=', got:\n${promoted.updatedSource}`,
  );
  assert.ok(
    !/^\s*test\s*\{/m.test(promoted.updatedSource),
    `must not emit a free-standing test block:\n${promoted.updatedSource}`,
  );
});

test("P49: promoteWatchProbeToTest appends into an existing single-line test block", () => {
  const src = "sq(x: int) -> int = x * x test { 2 -> 4, }\n//> sq(7)\n";
  const promoted = ext.promoteWatchProbeToTest(src, 1, "49");
  assert.equal(promoted.ok, true);
  assert.equal(promoted.targetFn, "sq");
  assert.equal(
    promoted.updatedSource.trim(),
    "sq(x: int) -> int = x * x test { 2 -> 4, 7 -> 49, }",
    `expected appended row inside single-line test block, got:\n${promoted.updatedSource}`,
  );
});

test("P49: promoteWatchProbeToTest appends into an existing multi-line test block", () => {
  const src = [
    "sq(x: int) -> int",
    "  test {",
    "    2 -> 4,",
    "  }",
    "  = x * x;",
    "//> sq(7)",
    "",
  ].join("\n");
  const promoted = ext.promoteWatchProbeToTest(src, 5, "49");
  assert.equal(promoted.ok, true);
  assert.ok(promoted.updatedSource.includes("2 -> 4,"));
  assert.ok(promoted.updatedSource.includes("7 -> 49,"));
  assert.ok(!promoted.updatedSource.includes("//> sq(7)"));
});

test("P49: promoteWatchProbeToTest rejects non-function-call probes and undeclared functions", () => {
  const srcExpr = "a = 1;\n//> a + 1\n";
  const resExpr = ext.promoteWatchProbeToTest(srcExpr, 1, "2");
  assert.equal(resExpr.ok, false, "non-call probe must return ok: false");
  assert.equal(resExpr.updatedSource, srcExpr, "source must remain unchanged");
  assert.ok(typeof resExpr.message === "string" && resExpr.message.length > 0, "must explain why");

  const srcUnknown = "sq(x: int) -> int = x * x;\n//> cube(3)\n";
  const resUnknown = ext.promoteWatchProbeToTest(srcUnknown, 1, "27");
  assert.equal(resUnknown.ok, false, "undeclared function probe must return ok: false");
  assert.equal(resUnknown.updatedSource, srcUnknown, "source must remain unchanged");
  assert.ok(typeof resUnknown.message === "string" && resUnknown.message.length > 0);
});

test("P49: promoteWatchProbeToTest preserves CRLF line endings", () => {
  const src = "sq(x: int) -> int = x * x;\r\n//> sq(7)\r\n";
  const promoted = ext.promoteWatchProbeToTest(src, 1, "49");
  assert.equal(promoted.ok, true);
  assert.ok(promoted.updatedSource.includes("\r\n"), "CRLF must be preserved");
  assert.equal(promoted.updatedSource, "sq(x: int) -> int = x * x test { 7 -> 49, }\r\n");
});

// ============================================================================
// P50: Single ESM renderer, real SVG DOM nodes (not raw textContent), no text/plain
// ============================================================================
test("P50: single renderer file (out/renderer.mjs only), no text/plain mime, and DOM SVG rendering", async () => {
  assert.equal(
    fs.existsSync(path.join(extRoot, "out/renderer.js")),
    false,
    "duplicate out/renderer.js must be removed",
  );
  const rendererMjsPath = path.join(extRoot, "out/renderer.mjs");
  assert.equal(fs.existsSync(rendererMjsPath), true, "out/renderer.mjs must exist");
  const rendererSrc = fs.readFileSync(rendererMjsPath, "utf8");
  assert.ok(
    !rendererSrc.includes("./out/renderer.js"),
    "renderer.mjs header must reference ./out/renderer.mjs, not ./out/renderer.js",
  );

  const rendererContrib = pkg.contributes.notebookRenderer[0];
  assert.equal(rendererContrib.entrypoint, "./out/renderer.mjs");
  assert.equal(
    rendererContrib.mimeTypes.includes("text/plain"),
    false,
    "notebookRenderer must not hijack text/plain",
  );

  const mod = await import(pathToFileURL(rendererMjsPath).href);
  const api = mod.activate();

  function makeNode(ns, tag) {
    return {
      namespaceURI: ns,
      tagName: tag,
      attrs: Object.create(null),
      children: [],
      textContent: "",
      setAttribute(k, v) { this.attrs[k] = String(v); },
      appendChild(c) { this.children.push(c); return c; },
    };
  }
  const fakeDoc = {
    createElementNS(ns, tag) { return makeNode(ns, tag); },
    createElement(tag) { return makeNode("http://www.w3.org/1999/xhtml", tag); },
  };
  const hostEl = makeNode("http://www.w3.org/1999/xhtml", "div");
  hostEl.ownerDocument = fakeDoc;

  api.renderOutputItem(
    {
      mime: "application/vnd.zed.dag-margin+json",
      json: () => ({ numLines: 2, maxLanes: 2, lineStrata: [0, 2], lineDirty: [false, true] }),
    },
    hostEl,
  );

  assert.equal(hostEl.textContent, "", "DAG SVG must not be dumped as raw textContent");
  assert.equal(hostEl.children.length, 1, "host element must contain the SVG node");
  const svg = hostEl.children[0];
  assert.equal(svg.namespaceURI, "http://www.w3.org/2000/svg");
  assert.equal(svg.tagName, "svg");
  assert.ok(svg.children.some((c) => c.tagName === "circle"), "SVG must contain circle nodes");
  assert.ok(svg.children.some((c) => c.tagName === "text" && c.textContent === "L2"), "SVG must contain L2 label");
});

// ============================================================================
// P51: Notebook cell.index identity, missing dep resolution/warning,
//      earlyCutoff key by cell ID, and Uint8Array deserialization.
// ============================================================================
test("P51: cell without metadata.cellId uses cell.index (no false #cellCycle) and earlyCutoff keys by cell ID", async () => {
  const ctrl = new ext.SketchbookNotebookController(null, {
    evaluator: async () => ({ ok: true, value: "same-output" }),
  });
  const nb = { uri: { toString: () => "file:///p51.znb" } };

  const cellA = { index: 0, document: { getText: () => "x = 1;" }, metadata: { deps: [] } };
  const resA = await ctrl.executeCells([cellA], nb);
  assert.equal(resA.ok, true);
  assert.equal(resA.results[0].earlyCutoff, false);

  const cellB = { index: 1, document: { getText: () => "y = 1;" }, metadata: { deps: [0] } };
  const resB = await ctrl.executeCells([cellB], nb);
  assert.equal(resB.ok, true, `expected cell B without cellId not to cycle, got err=${resB.err}`);
  assert.equal(resB.results[0].cellId, 1, "cellId must come from cell.index");
  assert.equal(
    resB.results[0].earlyCutoff,
    false,
    "cell B never ran before so earlyCutoff must be false even with same output as cell A",
  );
  assert.ok(
    Array.isArray(resB.missingDeps) && resB.missingDeps.includes(0),
    "missing upstream dep outside run list must be reported when notebook cannot supply it",
  );
});

test("P51: missing upstream dependencies are pulled from notebook.getCells() in topological order", async () => {
  const seen = [];
  const ctrl = new ext.SketchbookNotebookController(null, {
    evaluator: async (code) => {
      seen.push(code);
      return { ok: true, value: code };
    },
  });
  const cell0 = { index: 0, document: { getText: () => "x = 10;" }, metadata: { cellId: 0, deps: [] } };
  const cell1 = { index: 1, document: { getText: () => "y = x + 1;" }, metadata: { cellId: 1, deps: [0] } };
  const nb = {
    uri: { toString: () => "file:///p51_pull.znb" },
    getCells: () => [cell0, cell1],
  };

  const res = await ctrl.executeCells([cell1], nb);
  assert.equal(res.ok, true);
  assert.deepStrictEqual(seen, ["x = 10;", "y = x + 1;"], "upstream dep cell0 must run before cell1");
  assert.equal(res.results.length, 2);
});

test("P51: ZnbSerializer.deserializeNotebook decodes Uint8Array via TextDecoder", () => {
  const serializer = new ext.ZnbSerializer();
  const json = JSON.stringify({
    format: "znb",
    cells: [{ id: 0, kind: "code", source: "x = 42;", deps: [] }],
  });
  const bytes = new TextEncoder().encode(json);
  assert.ok(bytes instanceof Uint8Array);
  const doc = serializer.deserializeNotebook(bytes);
  assert.equal(doc.cells.length, 1);
  assert.equal(doc.cells[0].value, "x = 42;");
});

// ============================================================================
// P52: All extension test files wired into package.json npm test & CI workflow
// ============================================================================
test("P52: package.json test script and publish-vscode-extension.yml run all extension tests", () => {
  const testScript = (pkg.scripts && pkg.scripts.test) || "";
  const requiredTests = [
    "smoke.test.js",
    "audit_regressions.test.js",
    "audit_p34_regressions.test.mjs",
    "audit_p49_p52_regressions.test.mjs",
    "audit_codex_e1_e2_lsp_mcp_client.test.js",
    "lifecycle_mcp_e1_e2.test.js",
    "lspClient_audit_e1_e2.test.mjs",
    "test_lsp_mcp_client_e1_e2.mjs",
  ];
  for (const name of requiredTests) {
    assert.ok(testScript.includes(name), `package.json scripts.test missing ${name}`);
  }

  const wfPath = path.join(repoRoot, ".github/workflows/publish-vscode-extension.yml");
  const wf = fs.readFileSync(wfPath, "utf8");
  assert.ok(
    wf.includes("npm --prefix zed/tooling/vscode_ext test") ||
      (wf.includes("working-directory: zed/tooling/vscode_ext") && wf.includes("npm test")),
    "publish-vscode-extension.yml must run npm test for vscode_ext",
  );
});
