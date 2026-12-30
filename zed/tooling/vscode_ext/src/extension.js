"use strict";

const fs = require("fs");
const path = require("path");
const {
  DEFAULT_MAX_WIDTH, KNOWN_ZED_NOTIFICATIONS, MANIFEST_FILE, MAX_MANIFEST_ASCENT,
  ZedLspClient, ZedMcpClient, fileUriToFsPath, findNearestManifestRoot, formatFileWithZedc,
  frameMessage, fsPathToFileUri, parseFrames, parseJsonLines,
} = require("./lspClient");
const {
  DagMarginManager, buildDagMarginNotification, canDragLine, computeDagMarginLayout,
  extractLineDependencyGraph, extractWatchProbeExpr, formatWatchProbeInlay,
  parseWatchProbes, promoteWatchProbeToTest, selectDependencyCone,
} = require("./dagMargin");
const {
  NOTEBOOK_TYPE, RENDERER_MIME_DAG_MARGIN, RENDERER_MIME_SKETCHBOOK,
  SketchbookNotebookController, ZedKernelClient, ZnbSerializer,
  syncLiveDocument, topoSortCells,
} = require("./notebookController");
const { applyPublishedDiagnostics, registerLspLanguageProviders } = require("./lspProviders");
const {
  FILE_CHANGE_CHANGED, FILE_CHANGE_CREATED, FILE_CHANGE_DELETED, WATCH_GLOB,
  auditOptWithZedc, auditProofWithZedc, buildOptAuditArgs, buildRpDagWatchNotification,
  buildWatchedFilesNotification, inspectCacheWithZedc, queryAstMatchWithZedc,
  registerRpDagFileWatcher, runAstSearchCommand, runCacheInspectCommand,
  runOptAuditCommand, runProofAuditCommand, runZedcCli,
} = require("./cliCommands");

let vscode = null;
try { vscode = require("vscode"); } catch (_) { vscode = null; }

const DEBOUNCE_MS = 60;
const CHANGE_REASON_UNDO = 1;
const CHANGE_REASON_REDO = 2;
const ENTER_INSERT_RE = /^\r?\n[ \t]*(?:\/\/[\/!]?[ \t]*)?$/;

const COMMAND_IDS = Object.freeze([
  "zed.sketchbook.open",
  "zed.dagMargin.toggle",
  "zed.dagMargin.foldCone",
  "zed.liveDoc.sync",
  "zed.watchProbe.promoteToTest",
  "zed.commentReflow.reflowParagraph",
  "zed.astSearch.run",
  "zed.proof.audit",
  "zed.cache.inspect",
  "zed.opt.audit",
]);

function isCommentLineText(lineText) {
  if (typeof lineText !== "string") { return false; }
  const trimmed = lineText.trimStart();
  if (!trimmed.startsWith("//")) { return false; }
  return !trimmed.startsWith("////") && !trimmed.startsWith("//>");
}

function shouldTriggerReflow(ctx) {
  if (!ctx || ctx.enabled === false || ctx.applyingReflow) { return false; }
  if (ctx.languageId !== "zed") { return false; }
  if (ctx.reason === CHANGE_REASON_UNDO || ctx.reason === CHANGE_REASON_REDO) { return false; }
  if (ctx.selectionCount !== 1 || !ctx.isEmptySelection) { return false; }
  const changes = ctx.contentChanges;
  if (!Array.isArray(changes) || changes.length !== 1) { return false; }
  const change = changes[0];
  const hasInsert = typeof change.text === "string" && change.text.length > 0;
  const hasDelete = typeof change.rangeLength === "number" && change.rangeLength > 0;
  if (!hasInsert && !hasDelete) { return false; }
  if (hasInsert && ENTER_INSERT_RE.test(change.text)) { return false; }
  return isCommentLineText(ctx.cursorLineText);
}

function lspPosToIndex(text, line, character) {
  let curLine = 0;
  let lineStart = 0;
  while (curLine < line) {
    const nl = text.indexOf("\n", lineStart);
    if (nl === -1) { return text.length; }
    lineStart = nl + 1;
    curLine += 1;
  }
  const nextNl = text.indexOf("\n", lineStart);
  let lineEnd = nextNl === -1 ? text.length : nextNl;
  if (lineEnd > lineStart && text.charCodeAt(lineEnd - 1) === 13) { lineEnd -= 1; }
  return Math.min(lineStart + character, lineEnd);
}

function applyLspEdit(text, edit) {
  const startIdx = lspPosToIndex(text, edit.range.start.line, edit.range.start.character);
  const endIdx = lspPosToIndex(text, edit.range.end.line, edit.range.end.character);
  return text.slice(0, startIdx) + edit.newText + text.slice(endIdx);
}

let activeClient = null;
let activeMcp = null;
let activeDagMargin = null;
let activeNotebook = null;
let activeDiagnostics = null;
let activeWatcher = null;
let activeExtensionPath = null;
const timersByUri = new Map();

function resolveBundledZedcPath(extensionPath, platform) {
  if (typeof extensionPath !== "string" || extensionPath.length === 0) { return null; }
  const plat = platform || process.platform;
  const binName = plat === "win32" ? "zedc.exe" : "zedc";
  const candidate = path.join(extensionPath, "bin", binName);
  try {
    const st = fs.statSync(candidate);
    if (!st.isFile()) { return null; }
    if (plat !== "win32" && (st.mode & 0o111) === 0) {
      try { fs.chmodSync(candidate, 0o755); } catch (_) { /* read-only install dir */ }
    }
    return candidate;
  } catch (_) {
    return null;
  }
}

function resolveZedcBinaryPath(configuredPath, extensionPath, platform) {
  const raw = typeof configuredPath === "string" ? configuredPath.trim() : "";
  if (raw.length > 0 && raw !== "zedc" && raw !== "zedc.exe") {
    return raw;
  }
  const bundled = resolveBundledZedcPath(
    extensionPath || activeExtensionPath || path.resolve(__dirname, ".."),
    platform
  );
  return bundled || "zedc";
}

function readConfig(vs) {
  if (!vs || !vs.workspace || !vs.workspace.getConfiguration) {
    return {
      enable: true,
      maxWidth: DEFAULT_MAX_WIDTH,
      lspPath: resolveZedcBinaryPath("zedc"),
      livePatch: false,
      watchRpDag: true,
    };
  }
  const cfg = vs.workspace.getConfiguration("zed");
  return {
    enable: cfg.get("commentReflow.enable", true),
    maxWidth: cfg.get("commentReflow.maxWidth", DEFAULT_MAX_WIDTH),
    lspPath: resolveZedcBinaryPath(cfg.get("lsp.path", "zedc")),
    livePatch: cfg.get("lsp.livePatch", false),
    watchRpDag: cfg.get("rpDag.watchFiles", true),
  };
}

function resolveWorkspaceFolders(vs, docHint) {
  const out = [];
  const seen = new Set();
  const pushFolder = (uri, name) => {
    if (typeof uri !== "string" || uri.length === 0 || seen.has(uri)) { return; }
    seen.add(uri);
    out.push({ uri, name: name || `folder-${out.length}` });
  };
  const folders = vs && vs.workspace && vs.workspace.workspaceFolders;
  if (Array.isArray(folders)) {
    for (let i = 0; i < folders.length; i += 1) {
      const f = folders[i];
      if (f && f.uri) { pushFolder(f.uri.toString(), f.name || `folder-${i}`); }
    }
  }
  const candidateDocs = [];
  if (docHint) { candidateDocs.push(docHint); }
  if (vs && vs.window && vs.window.activeTextEditor && vs.window.activeTextEditor.document) {
    candidateDocs.push(vs.window.activeTextEditor.document);
  }
  if (vs && vs.workspace && Array.isArray(vs.workspace.textDocuments)) {
    for (const d of vs.workspace.textDocuments) { candidateDocs.push(d); }
  }
  for (const doc of candidateDocs) {
    if (!doc || (doc.languageId && doc.languageId !== "zed")) { continue; }
    const found = findNearestManifestRoot(doc);
    if (found) { pushFolder(found.rootUri, path.basename(found.manifestDir)); }
  }
  return out;
}

function getClient(vs, docHint) {
  const cfg = readConfig(vs);
  if (!activeClient) {
    const workspaceFolders = resolveWorkspaceFolders(vs, docHint);
    const rootUri = workspaceFolders.length > 0 ? workspaceFolders[0].uri : null;
    const manifestHint = docHint ? findNearestManifestRoot(docHint) : null;
    const cwd = manifestHint ? manifestHint.manifestDir : fileUriToFsPath(rootUri);
    activeClient = new ZedLspClient(cfg.lspPath, {
      maxWidth: cfg.maxWidth,
      livePatch: cfg.livePatch,
      rootUri,
      workspaceFolders,
      cwd,
      onSpawnError: (_err, bin) => {
        if (vs && vs.window && typeof vs.window.showWarningMessage === "function") {
          vs.window.showWarningMessage(
            `Zed LSP server "${bin}" could not be started. Install via "npm i -g @zedpl/cli" or set "zed.lsp.path" in settings.`
          );
        }
      },
    });
    if (activeDagMargin) {
      activeClient.onNotification("zed/dagMargin", (params) => {
        activeDagMargin.applyServerNotification(params);
      });
      activeClient.onNotification("zed/watchProbe", (params) => {
        activeDagMargin.applyWatchProbeNotification(params);
      });
    }
    activeClient.onNotification("textDocument/publishDiagnostics", (params) => {
      applyPublishedDiagnostics(vs, activeDiagnostics, params);
    });
  } else if (docHint && docHint.uri) {
    activeClient.ensureManifestRootForUri(docHint.uri.toString());
  }
  return activeClient;
}

function getMcpClient(vs) {
  const cfg = readConfig(vs);
  if (!activeMcp) {
    const activeDoc = vs && vs.window && vs.window.activeTextEditor && vs.window.activeTextEditor.document;
    const found = activeDoc ? findNearestManifestRoot(activeDoc) : null;
    const root = found ? found.manifestDir : null;
    activeMcp = new ZedMcpClient(cfg.lspPath, root ? { root } : {});
  }
  return activeMcp;
}

async function runReflowForEditor(vs, editor, state) {
  if (!vs || !editor || editor.document.languageId !== "zed") { return; }
  const doc = editor.document;
  const pos = editor.selection.active;
  const cfg = readConfig(vs);
  const reqVersion = doc.version;
  const client = getClient(vs, doc);
  const result = await client.reflowComment(
    doc.uri.toString(), pos.line, pos.character, cfg.maxWidth, doc.getText()
  );
  if (!result || !Array.isArray(result.edits) || result.edits.length === 0) { return; }
  if (editor.document.version !== reqVersion) { return; }
  state.applyingReflow = true;
  try {
    const applied = await editor.edit(
      (eb) => {
        for (const edit of result.edits) {
          const range = new vs.Range(
            new vs.Position(edit.range.start.line, edit.range.start.character),
            new vs.Position(edit.range.end.line, edit.range.end.character)
          );
          eb.replace(range, edit.newText);
        }
      },
      { undoStopBefore: false, undoStopAfter: false }
    );
    if (applied && result.cursor) {
      const nextPos = new vs.Position(result.cursor.line, result.cursor.character);
      editor.selection = new vs.Selection(nextPos, nextPos);
    }
  } finally {
    state.applyingReflow = false;
  }
}

async function openSketchbookCommand(vs) {
  if (vs.workspace && typeof vs.workspace.openNotebookDocument === "function") {
    const doc = await vs.workspace.openNotebookDocument(NOTEBOOK_TYPE, {
      cells: [{
        kind: 2,
        languageId: "zed",
        value: "main() -> int = 42;\n",
        metadata: { cellId: 0, deps: [], stratum: "WaveReactive" },
      }],
    });
    if (vs.window && typeof vs.window.showNotebookDocument === "function") {
      await vs.window.showNotebookDocument(doc);
    }
    return doc;
  }
  return null;
}

async function promoteWatchProbeCommand(vs, editor, dagMargin) {
  if (!editor || !editor.document) { return null; }
  const doc = editor.document;
  const lineIdx = editor.selection && editor.selection.active ? editor.selection.active.line : 0;
  const uri = doc.uri.toString();
  const cachedMap = dagMargin.probesByUri.get(uri);
  const cached = cachedMap ? cachedMap.get(lineIdx) : null;
  if (!cached || cached.result === null || cached.result === undefined || String(cached.result).trim() === "") {
    return { ok: false, targetFn: null, rowText: "", updatedSource: doc.getText() };
  }
  const docEol = doc.eol === 2 ? "\r\n" : doc.eol === 1 ? "\n" : undefined;
  let documentSymbols = null;
  if (activeClient && typeof activeClient.documentSymbols === "function") {
    try {
      const lspSyms = await activeClient.documentSymbols(uri, doc.getText());
      if (Array.isArray(lspSyms) && lspSyms.length > 0) {
        documentSymbols = lspSyms;
      }
    } catch (_) {
      documentSymbols = null;
    }
  }
  if (
    (!Array.isArray(documentSymbols) || documentSymbols.length === 0) &&
    vs.commands &&
    typeof vs.commands.executeCommand === "function"
  ) {
    try {
      const vsSyms = await vs.commands.executeCommand("vscode.executeDocumentSymbolProvider", doc.uri);
      if (Array.isArray(vsSyms) && vsSyms.length > 0) {
        documentSymbols = vsSyms;
      }
    } catch (_) {
      documentSymbols = null;
    }
  }
  const promoted = promoteWatchProbeToTest(doc.getText(), lineIdx, cached.result, {
    eol: docEol,
    documentSymbols,
  });
  if (promoted.ok && typeof editor.edit === "function" && vs.Range && vs.Position) {
    const fullEnd = new vs.Position(Math.max(0, doc.lineCount), 0);
    await editor.edit((eb) => {
      eb.replace(new vs.Range(new vs.Position(0, 0), fullEnd), promoted.updatedSource);
    });
  } else if (!promoted.ok && promoted.message && vs.window && typeof vs.window.showWarningMessage === "function") {
    vs.window.showWarningMessage(promoted.message);
  }
  return promoted;
}

function activate(context, vscodeOverride) {
  const vs = vscodeOverride || vscode;
  if (!vs || !context || !Array.isArray(context.subscriptions)) { return null; }
  activeExtensionPath = (typeof context.extensionPath === "string" && context.extensionPath)
    || (context.extensionUri && context.extensionUri.fsPath)
    || path.resolve(__dirname, "..");
  const cfg = readConfig(vs);
  const state = { applyingReflow: false };
  activeDagMargin = new DagMarginManager(vs);
  activeNotebook = new SketchbookNotebookController(vs, { binaryPath: cfg.lspPath });
  const serializer = new ZnbSerializer();

  if (vs.workspace && typeof vs.workspace.registerNotebookSerializer === "function") {
    context.subscriptions.push(vs.workspace.registerNotebookSerializer(NOTEBOOK_TYPE, serializer));
  }
  context.subscriptions.push(activeDagMargin, activeNotebook);
  activeDiagnostics = registerLspLanguageProviders(vs, context, getClient);
  if (cfg.watchRpDag) {
    activeWatcher = registerRpDagFileWatcher(vs, () => activeClient);
    if (activeWatcher) { context.subscriptions.push(activeWatcher); }
  }

  if (vs.languages && typeof vs.languages.registerDocumentFormattingEditProvider === "function") {
    context.subscriptions.push(
      vs.languages.registerDocumentFormattingEditProvider("zed", {
        async provideDocumentFormattingEdits(doc) {
          const client = getClient(vs, doc);
          const edits = await client.formatDocument(doc.uri.toString(), doc.getText());
          if (!Array.isArray(edits)) { return []; }
          return edits.map(
            (e) => new vs.TextEdit(
              new vs.Range(
                new vs.Position(e.range.start.line, e.range.start.character),
                new vs.Position(e.range.end.line, e.range.end.character)
              ),
              e.newText
            )
          );
        },
      })
    );
  }

  if (vs.workspace && typeof vs.workspace.onDidSaveTextDocument === "function") {
    context.subscriptions.push(
      vs.workspace.onDidSaveTextDocument((doc) => {
        if (doc && doc.languageId === "zed" && activeClient) {
          activeClient.didSave(doc.uri.toString(), doc.getText());
        }
      })
    );
  }

  context.subscriptions.push(
    vs.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === "zed") {
        const client = getClient(vs, doc);
        client.ensureManifestRootForUri(doc.uri.toString());
        client.initialize().catch(() => {});
        client.didOpen(doc.uri.toString(), doc.getText());
        const editor = vs.window.activeTextEditor;
        if (editor && editor.document === doc) { activeDagMargin.refreshEditor(editor); }
      }
    }),
    vs.workspace.onDidCloseTextDocument((doc) => {
      const uri = doc.uri.toString();
      if (timersByUri.has(uri)) { clearTimeout(timersByUri.get(uri)); timersByUri.delete(uri); }
      if (activeDiagnostics && doc.uri && typeof activeDiagnostics.delete === "function") {
        activeDiagnostics.delete(doc.uri);
      }
      if (doc.languageId === "zed" && activeClient) { activeClient.didClose(uri); }
    }),
    vs.workspace.onDidChangeTextDocument((event) => {
      const doc = event.document;
      if (doc.languageId !== "zed") { return; }
      if (activeClient) { activeClient.didChange(doc.uri.toString(), doc.version, doc.getText()); }
      const editor = vs.window.activeTextEditor;
      if (!editor || editor.document !== doc) { return; }
      activeDagMargin.refreshEditor(editor);
      const liveCfg = readConfig(vs);
      const sel = editor.selection;
      const lineIdx = Math.min(sel.active.line, Math.max(0, doc.lineCount - 1));
      const ctx = {
        enabled: liveCfg.enable,
        applyingReflow: state.applyingReflow,
        languageId: doc.languageId,
        reason: event.reason,
        selectionCount: editor.selections.length,
        isEmptySelection: sel.isEmpty,
        contentChanges: event.contentChanges,
        cursorLineText: doc.lineAt(lineIdx).text,
      };
      if (!shouldTriggerReflow(ctx)) { return; }
      const uri = doc.uri.toString();
      if (timersByUri.has(uri)) { clearTimeout(timersByUri.get(uri)); }
      timersByUri.set(uri, setTimeout(() => {
        timersByUri.delete(uri);
        runReflowForEditor(vs, editor, state).catch(() => {});
      }, DEBOUNCE_MS));
    }),
    vs.commands.registerCommand("zed.sketchbook.open", () => openSketchbookCommand(vs)),
    vs.commands.registerCommand("zed.dagMargin.toggle", () =>
      activeDagMargin.toggle(vs.window.activeTextEditor)
    ),
    vs.commands.registerCommand("zed.dagMargin.foldCone", () =>
      activeDagMargin.foldConeForEditor(vs.window.activeTextEditor)
    ),
    vs.commands.registerCommand("zed.liveDoc.sync", () => {
      const editor = vs.window.activeTextEditor;
      return editor && editor.document ? syncLiveDocument(editor.document.getText()) : null;
    }),
    vs.commands.registerCommand("zed.watchProbe.promoteToTest", () =>
      promoteWatchProbeCommand(vs, vs.window.activeTextEditor, activeDagMargin)
    ),
    vs.commands.registerCommand("zed.commentReflow.reflowParagraph", () => {
      const editor = vs.window.activeTextEditor;
      return editor ? runReflowForEditor(vs, editor, state) : undefined;
    }),
    vs.commands.registerCommand("zed.astSearch.run", (pattern) =>
      runAstSearchCommand(vs, () => activeClient, readConfig(vs).lspPath, pattern)
    ),
    vs.commands.registerCommand("zed.proof.audit", (target) =>
      runProofAuditCommand(vs, readConfig(vs).lspPath, target)
    ),
    vs.commands.registerCommand("zed.cache.inspect", (action) =>
      runCacheInspectCommand(readConfig(vs).lspPath, action)
    ),
    vs.commands.registerCommand("zed.opt.audit", (targetOrOpts) =>
      runOptAuditCommand(vs, readConfig(vs).lspPath, targetOrOpts)
    )
  );

  if (vs.workspace && Array.isArray(vs.workspace.textDocuments)) {
    for (const doc of vs.workspace.textDocuments) {
      if (doc && doc.languageId === "zed" && doc.uri && typeof doc.getText === "function") {
        const client = getClient(vs, doc);
        client.ensureManifestRootForUri(doc.uri.toString());
        client.initialize().catch(() => {});
        client.didOpen(doc.uri.toString(), doc.getText());
        const editor = vs.window && vs.window.activeTextEditor;
        if (editor && editor.document === doc) { activeDagMargin.refreshEditor(editor); }
      }
    }
  }

  return {
    dagMargin: activeDagMargin,
    notebook: activeNotebook,
    getClient: () => getClient(vs),
    getMcpClient: () => getMcpClient(vs),
  };
}

function deactivate() {
  activeExtensionPath = null;
  for (const timer of timersByUri.values()) { clearTimeout(timer); }
  timersByUri.clear();
  if (activeWatcher) { activeWatcher.dispose(); activeWatcher = null; }
  if (activeDagMargin) { activeDagMargin.dispose(); activeDagMargin = null; }
  if (activeNotebook) { activeNotebook.dispose(); activeNotebook = null; }
  if (activeMcp) { activeMcp.close(); activeMcp = null; }
  if (activeDiagnostics && typeof activeDiagnostics.clear === "function") {
    activeDiagnostics.clear();
  }
  activeDiagnostics = null;
  if (activeClient) {
    const client = activeClient;
    activeClient = null;
    return client.shutdownAndExit();
  }
  return undefined;
}

module.exports = {
  COMMAND_IDS, DEFAULT_MAX_WIDTH, DEBOUNCE_MS, DagMarginManager, FILE_CHANGE_CHANGED,
  FILE_CHANGE_CREATED, FILE_CHANGE_DELETED, KNOWN_ZED_NOTIFICATIONS, MANIFEST_FILE,
  MAX_MANIFEST_ASCENT, NOTEBOOK_TYPE, RENDERER_MIME_DAG_MARGIN, RENDERER_MIME_SKETCHBOOK,
  SketchbookNotebookController, WATCH_GLOB, ZedKernelClient, ZedLspClient, ZedMcpClient,
  ZnbSerializer, activate, applyLspEdit, auditOptWithZedc, auditProofWithZedc,
  buildDagMarginNotification, buildOptAuditArgs, buildRpDagWatchNotification,
  buildWatchedFilesNotification, canDragLine, computeDagMarginLayout, deactivate,
  extractLineDependencyGraph, extractWatchProbeExpr, fileUriToFsPath, findNearestManifestRoot,
  formatFileWithZedc, formatWatchProbeInlay, frameMessage, fsPathToFileUri, inspectCacheWithZedc,
  isCommentLineText, lspPosToIndex, parseFrames, parseJsonLines, parseWatchProbes,
  promoteWatchProbeCommand, promoteWatchProbeToTest, queryAstMatchWithZedc, registerRpDagFileWatcher,
  resolveBundledZedcPath, resolveWorkspaceFolders, resolveZedcBinaryPath, runAstSearchCommand,
  runCacheInspectCommand, runOptAuditCommand,
  runProofAuditCommand, runZedcCli, selectDependencyCone, shouldTriggerReflow, syncLiveDocument,
  topoSortCells,
};
