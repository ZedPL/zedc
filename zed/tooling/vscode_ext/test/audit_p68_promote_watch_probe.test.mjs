import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const here = path.dirname(fileURLToPath(import.meta.url));
const extRoot = path.resolve(here, "..");
const ext = require(path.join(extRoot, "src/extension.js"));

function resolveZedcBinary() {
  const candidates = [
    process.env.ZEDC_BIN,
    process.env.ZED_STAGE2_BIN,
    "zedc",
  ].filter(Boolean);
  for (const bin of candidates) {
    try {
      execFileSync(bin, ["--version"], { stdio: "pipe" });
      return bin;
    } catch (_) {
      // Try next candidate.
    }
  }
  return null;
}

const ZEDC_BIN = resolveZedcBinary();

function assertZedcCheckPasses(source, label) {
  if (!ZEDC_BIN) {
    return;
  }
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "zed_p68_"));
  const file = path.join(dir, `${label}.zed`);
  try {
    fs.writeFileSync(file, source, "utf8");
    const out = execFileSync(ZEDC_BIN, ["check", file], { encoding: "utf8", stdio: "pipe" });
    assert.ok(out.includes("ok:"), `expected zedc check ok for ${label}, got:\n${out}`);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test("P68.1: multi-parameter function call wraps arguments in parentheses and passes zedc check", () => {
  const src = "add(a: int, b: int) -> int = a + b;\n//> add(2, 3)\n";
  const res = ext.promoteWatchProbeToTest(src, 1, "5");
  assert.equal(res.ok, true);
  assert.equal(res.targetFn, "add");
  assert.equal(res.rowText, "(2, 3) -> 5");
  assert.equal(res.updatedSource.trim(), "add(a: int, b: int) -> int = a + b test { (2, 3) -> 5, }");
  assertZedcCheckPasses(res.updatedSource, "p68_multi_param");
});

test("P68.2: zero-parameter function call emits () -> val and passes zedc check", () => {
  const src = "f() -> int = 7;\n//> f()\n";
  const res = ext.promoteWatchProbeToTest(src, 1, "7");
  assert.equal(res.ok, true);
  assert.equal(res.targetFn, "f");
  assert.equal(res.rowText, "() -> 7");
  assert.equal(res.updatedSource.trim(), "f() -> int = 7 test { () -> 7, }");
  assertZedcCheckPasses(res.updatedSource, "p68_zero_param");
});

test("P68.3: one-line sq(x) followed by cube(x) with test block creates a new test block on sq, never touching cube", () => {
  const src = [
    "sq(x: int) -> int = x * x;",
    "cube(x: int) -> int = x * x * x test { 2 -> 8, }",
    "//> sq(7)",
    "",
  ].join("\n");
  const res = ext.promoteWatchProbeToTest(src, 2, "49");
  assert.equal(res.ok, true);
  assert.equal(res.targetFn, "sq");
  assert.equal(
    res.updatedSource,
    [
      "sq(x: int) -> int = x * x test { 7 -> 49, }",
      "cube(x: int) -> int = x * x * x test { 2 -> 8, }",
      "",
    ].join("\n"),
  );
  assertZedcCheckPasses(res.updatedSource, "p68_sq_before_cube");
});

test("P68.4: semicolon inside string literal is skipped and test block attaches after body", () => {
  const src = 'u(x: int) -> Utf8String = "a;b";\n//> u(1)\n';
  const res = ext.promoteWatchProbeToTest(src, 1, '"a;b"');
  assert.equal(res.ok, true);
  assert.equal(res.targetFn, "u");
  assert.equal(res.updatedSource.trim(), 'u(x: int) -> Utf8String = "a;b" test { 1 -> "a;b", }');
  assertZedcCheckPasses(res.updatedSource, "p68_semi_in_string");
});

test("P68.5: // inside string literal is not treated as a comment and does not leak to next function", () => {
  const src = [
    'u(x: int) -> Utf8String = "http://a";',
    "v(x: int) -> int = x;",
    "//> u(1)",
    "",
  ].join("\n");
  const res = ext.promoteWatchProbeToTest(src, 2, '"http://a"');
  assert.equal(res.ok, true);
  assert.equal(res.targetFn, "u");
  assert.equal(
    res.updatedSource,
    [
      'u(x: int) -> Utf8String = "http://a" test { 1 -> "http://a", }',
      "v(x: int) -> int = x;",
      "",
    ].join("\n"),
  );
  assertZedcCheckPasses(res.updatedSource, "p68_slash_in_string");
});

test("P68.6: respects LSP documentSymbols range and never touches sibling function symbols", () => {
  const src = [
    "sq(x: int) -> int = x * x;",
    "cube(x: int) -> int = x * x * x test { 2 -> 8, }",
    "//> sq(7)",
    "",
  ].join("\n");
  const documentSymbols = [
    {
      name: "sq",
      kind: 12,
      range: { start: { line: 0, character: 0 }, end: { line: 0, character: 26 } },
    },
    {
      name: "cube",
      kind: 12,
      range: { start: { line: 1, character: 0 }, end: { line: 1, character: 48 } },
    },
  ];
  const res = ext.promoteWatchProbeToTest(src, 2, "49", { documentSymbols });
  assert.equal(res.ok, true);
  assert.equal(
    res.updatedSource,
    [
      "sq(x: int) -> int = x * x test { 7 -> 49, }",
      "cube(x: int) -> int = x * x * x test { 2 -> 8, }",
      "",
    ].join("\n"),
  );
  assertZedcCheckPasses(res.updatedSource, "p68_document_symbols");
});

test("P68.7: single-arg call with nested comma is not wrapped, while multi-call expression is rejected", () => {
  const src = [
    "add(a: int, b: int) -> int = a + b;",
    "id(x: int) -> int = x;",
    "//> id(add(1, 2))",
    "",
  ].join("\n");
  const res = ext.promoteWatchProbeToTest(src, 2, "3");
  assert.equal(res.ok, true);
  assert.equal(res.rowText, "add(1, 2) -> 3");
  assert.ok(res.updatedSource.includes("id(x: int) -> int = x test { add(1, 2) -> 3, }"));
  assertZedcCheckPasses(res.updatedSource, "p68_single_nested_arg");

  const multiExpr = "id(x: int) -> int = x;\n//> id(1) + id(2)\n";
  const rejected = ext.promoteWatchProbeToTest(multiExpr, 1, "3");
  assert.equal(rejected.ok, false, "compound expression with two calls must be rejected");
  assert.equal(rejected.updatedSource, multiExpr);
});

test("P68.8: existing test block containing } inside string literal appends cleanly", () => {
  const src = 'u(x: int) -> Utf8String = "a}b" test { 0 -> "a}b", }\n//> u(1)\n';
  const res = ext.promoteWatchProbeToTest(src, 1, '"a}b"');
  assert.equal(res.ok, true);
  assert.equal(
    res.updatedSource.trim(),
    'u(x: int) -> Utf8String = "a}b" test { 0 -> "a}b", 1 -> "a}b", }',
  );
  assertZedcCheckPasses(res.updatedSource, "p68_brace_in_test_string");
});

test("P68.9: promoteWatchProbeCommand queries document symbols from VS Code provider and applies valid edit", async () => {
  const src = [
    "sq(x: int) -> int = x * x;",
    "cube(x: int) -> int = x * x * x test { 2 -> 8, }",
    "//> sq(7)",
    "",
  ].join("\n");
  let queriedCmd = null;
  let replacedText = null;
  const fakeVs = {
    Position: class Position { constructor(line, character) { this.line = line; this.character = character; } },
    Range: class Range { constructor(start, end) { this.start = start; this.end = end; } },
    commands: {
      async executeCommand(cmd, uri) {
        queriedCmd = cmd;
        if (cmd === "vscode.executeDocumentSymbolProvider") {
          return [
            {
              name: "sq",
              kind: 12,
              range: { start: { line: 0, character: 0 }, end: { line: 0, character: 26 } },
            },
            {
              name: "cube",
              kind: 12,
              range: { start: { line: 1, character: 0 }, end: { line: 1, character: 48 } },
            },
          ];
        }
        return [];
      },
    },
    window: { showWarningMessage() {} },
  };
  const docUri = { toString: () => "file:///p68_cmd.zed" };
  const fakeEditor = {
    document: { uri: docUri, eol: 1, lineCount: 4, getText: () => src },
    selection: { active: { line: 2, character: 0 } },
    async edit(fn) {
      fn({ replace(_range, text) { replacedText = text; } });
      return true;
    },
  };
  const fakeDagMargin = {
    probesByUri: new Map([["file:///p68_cmd.zed", new Map([[2, { result: "49" }]])]]),
  };
  const res = await ext.promoteWatchProbeCommand(fakeVs, fakeEditor, fakeDagMargin);
  assert.equal(queriedCmd, "vscode.executeDocumentSymbolProvider");
  assert.equal(res.ok, true);
  assert.equal(
    replacedText,
    [
      "sq(x: int) -> int = x * x test { 7 -> 49, }",
      "cube(x: int) -> int = x * x * x test { 2 -> 8, }",
      "",
    ].join("\n"),
  );
  assertZedcCheckPasses(replacedText, "p68_cmd_document_symbols");
});

test("P68.10 (W63): multi-line test block without trailing comma inserts comma before new row", () => {
  const src = [
    "sq(x: int) -> int = x * x test {",
    "    1 -> 1,",
    "    2 -> 4",
    "}",
    "//> sq(7)",
    "",
  ].join("\n");
  const res = ext.promoteWatchProbeToTest(src, 4, "49");
  assert.equal(res.ok, true);
  assert.equal(
    res.updatedSource,
    [
      "sq(x: int) -> int = x * x test {",
      "    1 -> 1,",
      "    2 -> 4,",
      "    7 -> 49,",
      "}",
      "",
    ].join("\n"),
  );
  assertZedcCheckPasses(res.updatedSource, "w63_multiline_no_trailing_comma");

  // Also test string literal at end of row + trailing comment + empty multi-line block.
  const strSrc = [
    'greet(x: int) -> Utf8String = "hi" test {',
    '    1 -> "hi" // no comma',
    "}",
    "//> greet(2)",
    "",
  ].join("\n");
  const strRes = ext.promoteWatchProbeToTest(strSrc, 3, '"hi"');
  assert.equal(strRes.ok, true);
  assert.equal(
    strRes.updatedSource,
    [
      'greet(x: int) -> Utf8String = "hi" test {',
      '    1 -> "hi", // no comma',
      '    2 -> "hi",',
      "}",
      "",
    ].join("\n"),
  );
  assertZedcCheckPasses(strRes.updatedSource, "w63_multiline_string_and_comment");

  const emptyMulti = [
    "id(x: int) -> int = x test {",
    "}",
    "//> id(5)",
    "",
  ].join("\n");
  const emptyRes = ext.promoteWatchProbeToTest(emptyMulti, 2, "5");
  assert.equal(emptyRes.ok, true);
  assert.equal(
    emptyRes.updatedSource,
    [
      "id(x: int) -> int = x test {",
      "    5 -> 5,",
      "}",
      "",
    ].join("\n"),
  );
  assertZedcCheckPasses(emptyRes.updatedSource, "w63_multiline_empty_block");
});
