"use strict";

const { spawn, execFile } = require("child_process");
const fs = require("fs");
const path = require("path");
const { fileURLToPath, pathToFileURL } = require("url");

const DEFAULT_MAX_WIDTH = 110;
const MANIFEST_FILE = "zed.manifest";
const MAX_MANIFEST_ASCENT = 16;

function fileUriToFsPath(input) {
  if (!input) { return null; }
  if (typeof input === "object") {
    if (typeof input.fsPath === "string" && input.fsPath.length > 0) { return input.fsPath; }
    if (input.uri) { return fileUriToFsPath(input.uri); }
    if (typeof input.toString === "function") { return fileUriToFsPath(input.toString()); }
    return null;
  }
  if (typeof input !== "string" || input.length === 0 || input.includes("\0")) { return null; }
  if (input.startsWith("file://")) {
    try {
      const p = fileURLToPath(input);
      return p && !p.includes("\0") ? p : null;
    } catch (_) {
      return null;
    }
  }
  if (/^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(input) && !/^[a-zA-Z]:[\\/]/.test(input)) { return null; }
  return path.resolve(input);
}

function fsPathToFileUri(fsPath) {
  if (typeof fsPath !== "string" || fsPath.length === 0) { return null; }
  return pathToFileURL(path.resolve(fsPath)).toString();
}

function isRegularFile(candidate) {
  try { return fs.statSync(candidate).isFile(); } catch (_) { return false; }
}

function isExistingDir(candidate) {
  try { return fs.statSync(candidate).isDirectory(); } catch (_) { return false; }
}

function findNearestManifestRoot(filePathOrUri, options) {
  const fsPath = fileUriToFsPath(filePathOrUri);
  if (!fsPath) { return null; }
  const opts = options || {};
  const maxAscent = Number.isInteger(opts.maxAscent) && opts.maxAscent >= 0
    ? opts.maxAscent
    : MAX_MANIFEST_ASCENT;
  let cur = isExistingDir(fsPath) ? path.resolve(fsPath) : path.dirname(path.resolve(fsPath));
  for (let depth = 0; depth <= maxAscent; depth += 1) {
    const parent = path.dirname(cur);
    if (parent === cur) { break; }
    const manifestPath = path.join(cur, MANIFEST_FILE);
    if (isRegularFile(manifestPath)) {
      return { manifestDir: cur, manifestPath, rootUri: fsPathToFileUri(cur) };
    }
    cur = parent;
  }
  return null;
}

const KNOWN_ZED_NOTIFICATIONS = Object.freeze([
  "zed/dagMargin",
  "zed/watchProbe",
  "zed/liveDocSync",
  "zed/notebookCellResult",
  "zed/rpDagChanged",
  "workspace/didChangeWatchedFiles",
]);

function frameMessage(obj) {
  const body = JSON.stringify(obj);
  const byteLen = Buffer.byteLength(body, "utf8");
  return Buffer.from(`Content-Length: ${byteLen}\r\n\r\n${body}`, "utf8");
}

function parseFrames(buffer) {
  const messages = [];
  let offset = 0;
  while (offset < buffer.length) {
    let sepIdx = buffer.indexOf("\r\n\r\n", offset);
    let sepLen = 4;
    if (sepIdx === -1) {
      sepIdx = buffer.indexOf("\n\n", offset);
      sepLen = 2;
    }
    if (sepIdx === -1) { break; }
    const headerStr = buffer.subarray(offset, sepIdx).toString("ascii");
    let contentLen = -1;
    for (const rawLine of headerStr.split(/\r?\n/)) {
      const colon = rawLine.indexOf(":");
      if (colon === -1) { continue; }
      const name = rawLine.slice(0, colon).trim().toLowerCase();
      if (name === "content-length") {
        const rawVal = rawLine.slice(colon + 1).trim();
        if (/^\d+$/.test(rawVal)) { contentLen = Number.parseInt(rawVal, 10); }
      }
    }
    if (contentLen < 0) { throw new Error("Invalid or missing Content-Length header"); }
    const bodyStart = sepIdx + sepLen;
    const bodyEnd = bodyStart + contentLen;
    if (bodyEnd > buffer.length) { break; }
    messages.push(JSON.parse(buffer.subarray(bodyStart, bodyEnd).toString("utf8")));
    offset = bodyEnd;
  }
  return {
    messages,
    remainder: offset === 0 ? buffer : Buffer.from(buffer.subarray(offset)),
  };
}

function parseJsonLines(text) {
  const messages = [];
  let start = 0;
  while (start < text.length) {
    const nl = text.indexOf("\n", start);
    if (nl === -1) { break; }
    const line = text.slice(start, nl).trim();
    start = nl + 1;
    if (line.length > 0) { messages.push(JSON.parse(line)); }
  }
  return { messages, remainder: text.slice(start) };
}

class ZedLspClient {
  constructor(binaryPath, options) {
    const opts = options || {};
    this.binaryPath = binaryPath || "zedc";
    this.maxWidth = opts.maxWidth || DEFAULT_MAX_WIDTH;
    this.dotAssign = Boolean(opts.dotAssign);
    this.livePatchEnabled = Boolean(opts.livePatch);
    this.rootUri = opts.rootUri || null;
    this.workspaceFolders = Array.isArray(opts.workspaceFolders)
      ? opts.workspaceFolders.map((f) => ({ uri: f.uri, name: f.name }))
      : [];
    this.cwd = typeof opts.cwd === "string" && isExistingDir(opts.cwd) ? opts.cwd : null;
    this.onSpawnError = typeof opts.onSpawnError === "function" ? opts.onSpawnError : null;
    this.spawnWarned = false;
    this.openDocs = new Set();
    this.docTexts = new Map();
    this.docVersions = new Map();
    this.manifestRootsByDoc = new Map();
    this.sentWorkspaceFolderUris = new Set();
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.notificationHandlers = new Map();
    this.rxBuffer = Buffer.alloc(0);
    this.initialized = false;
    this.initPromise = null;
  }

  onNotification(method, handler) {
    if (!this.notificationHandlers.has(method)) {
      this.notificationHandlers.set(method, new Set());
    }
    const set = this.notificationHandlers.get(method);
    set.add(handler);
    return { dispose: () => { set.delete(handler); } };
  }

  start() {
    if (this.proc) { return; }
    const args = ["lsp", "--max-width", String(this.maxWidth)];
    if (this.dotAssign) { args.push("--dot-assign"); }
    if (this.livePatchEnabled) { args.push("--live-patch"); }
    const spawnOpts = { stdio: ["pipe", "pipe", "ignore"] };
    if (this.cwd && isExistingDir(this.cwd)) { spawnOpts.cwd = this.cwd; }
    const child = spawn(this.binaryPath, args, spawnOpts);
    this.proc = child;
    if (child.stdin) { child.stdin.on("error", () => {}); }
    child.stdout.on("data", (chunk) => this._onData(chunk));
    child.on("exit", () => this._rejectAll(new Error("zedc lsp exited")));
    child.on("error", (err) => {
      if (err && err.code === "ENOENT" && !this.spawnWarned && this.onSpawnError) {
        this.spawnWarned = true;
        this.onSpawnError(err, this.binaryPath);
      }
      this._rejectAll(err);
    });
  }

  _onData(chunk) {
    this.rxBuffer = Buffer.concat([this.rxBuffer, chunk]);
    let parsed;
    try {
      parsed = parseFrames(this.rxBuffer);
    } catch (err) {
      this._rejectAll(err);
      return;
    }
    this.rxBuffer = parsed.remainder;
    for (const msg of parsed.messages) { this._dispatchMessage(msg); }
  }

  _dispatchMessage(msg) {
    if (Object.prototype.hasOwnProperty.call(msg, "id") && this.pending.has(msg.id)) {
      const entry = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      if (msg.error) { entry.reject(new Error(`LSP error ${msg.error.code}: ${msg.error.message}`)); }
      else { entry.resolve(msg.result); }
      return;
    }
    if (typeof msg.method === "string") {
      const handlers = this.notificationHandlers.get(msg.method);
      if (handlers) { for (const fn of handlers) { fn(msg.params); } }
    }
  }

  _rejectAll(err) {
    for (const entry of this.pending.values()) { entry.reject(err); }
    this.pending.clear();
    this.proc = null;
    this.initialized = false;
    this.initPromise = null;
    this.rxBuffer = Buffer.alloc(0);
    this.openDocs.clear();
    this.docTexts.clear();
    this.docVersions.clear();
    this.manifestRootsByDoc.clear();
    this.sentWorkspaceFolderUris.clear();
  }

  ensureWorkspaceFolder(folderUri, name) {
    if (typeof folderUri !== "string" || folderUri.length === 0) { return false; }
    const exists = this.workspaceFolders.some((f) => f && f.uri === folderUri);
    if (!this.rootUri) { this.rootUri = folderUri; }
    if (exists) { return false; }
    const folder = {
      uri: folderUri,
      name: name || path.basename(fileUriToFsPath(folderUri) || "zed-pkg"),
    };
    this.workspaceFolders.push(folder);
    if (this.initialized && this.proc) {
      this.sentWorkspaceFolderUris.add(folderUri);
      this.notify("workspace/didChangeWorkspaceFolders", {
        event: { added: [folder], removed: [] },
      });
    }
    return true;
  }

  ensureManifestRootForUri(docUri) {
    const found = findNearestManifestRoot(docUri);
    if (!found) { return null; }
    this.manifestRootsByDoc.set(String(docUri), found);
    this.ensureWorkspaceFolder(found.rootUri, path.basename(found.manifestDir));
    return found;
  }

  request(method, params) {
    this.start();
    const id = this.nextId++;
    const payload = { jsonrpc: "2.0", id, method, params };
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.proc.stdin.write(frameMessage(payload));
    });
  }

  notify(method, params) {
    this.start();
    this.proc.stdin.write(frameMessage({ jsonrpc: "2.0", method, params }));
  }

  buildClientCapabilities() {
    return {
      textDocument: {
        synchronization: { didSave: true },
        hover: { contentFormat: ["markdown", "plaintext"] },
        definition: { linkSupport: true },
        completion: { completionItem: { snippetSupport: true } },
        formatting: { dynamicRegistration: false },
        diagnostic: { dynamicRegistration: false },
        inlayHint: { dynamicRegistration: false },
        semanticTokens: { requests: { full: true } },
      },
      workspace: {
        workspaceFolders: true,
        didChangeWatchedFiles: { dynamicRegistration: true },
      },
      experimental: {
        zed: {
          astSearch: true,
          reflowComment: true,
          watchProbes: true,
          livePatch: this.livePatchEnabled,
          rpDagWatcher: true,
        },
      },
    };
  }

  initialize() {
    if (this.initialized) { return Promise.resolve(null); }
    if (!this.initPromise) {
      const initParams = {
        processId: process.pid,
        rootUri: this.rootUri,
        capabilities: this.buildClientCapabilities(),
      };
      this.sentWorkspaceFolderUris = new Set();
      if (this.workspaceFolders && this.workspaceFolders.length > 0) {
        initParams.workspaceFolders = this.workspaceFolders.slice();
        for (const f of initParams.workspaceFolders) {
          if (f && f.uri) { this.sentWorkspaceFolderUris.add(f.uri); }
        }
      }
      this.initPromise = this.request("initialize", initParams).then(
        (res) => {
          this.notify("initialized", {});
          this.initialized = true;
          const pending = this.workspaceFolders.filter(
            (f) => f && f.uri && !this.sentWorkspaceFolderUris.has(f.uri)
          );
          if (pending.length > 0 && this.proc) {
            for (const f of pending) { this.sentWorkspaceFolderUris.add(f.uri); }
            this.notify("workspace/didChangeWorkspaceFolders", {
              event: { added: pending, removed: [] },
            });
          }
          return res;
        },
        (err) => { this.initPromise = null; throw err; }
      );
    }
    return this.initPromise;
  }

  didOpen(uri, text) {
    this.ensureManifestRootForUri(uri);
    this.openDocs.add(uri);
    this.docTexts.set(uri, text);
    this.docVersions.set(uri, 1);
    this.notify("textDocument/didOpen", {
      textDocument: { uri, languageId: "zed", version: 1, text },
    });
  }

  ensureOpen(uri, text) {
    if (typeof text !== "string") { return; }
    if (!this.openDocs.has(uri)) { this.didOpen(uri, text); }
    else if (this.docTexts.get(uri) !== text) {
      this.didChange(uri, (this.docVersions.get(uri) || 1) + 1, text);
    }
  }

  didChange(uri, version, text) {
    this.openDocs.add(uri);
    this.docTexts.set(uri, text);
    this.docVersions.set(uri, version);
    this.notify("textDocument/didChange", {
      textDocument: { uri, version },
      contentChanges: [{ text }],
    });
  }

  didSave(uri, text) {
    const params = { textDocument: { uri } };
    if (typeof text === "string") { params.text = text; }
    this.notify("textDocument/didSave", params);
  }

  didClose(uri) {
    this.openDocs.delete(uri);
    this.docTexts.delete(uri);
    this.docVersions.delete(uri);
    this.notify("textDocument/didClose", { textDocument: { uri } });
  }

  didChangeWatchedFiles(changes) {
    this.notify("workspace/didChangeWatchedFiles", {
      changes: Array.isArray(changes) ? changes : [],
    });
  }

  notifyRpDagChanged(uri, changeType, affectedPackages) {
    this.notify("zed/rpDagChanged", {
      uri: String(uri),
      changeType,
      affectedPackages: Array.isArray(affectedPackages) ? affectedPackages : [],
    });
  }

  async reflowComment(uri, line, character, maxWidth, text) {
    await this.initialize();
    const params = {
      textDocument: { uri },
      position: { line, character },
      maxWidth: maxWidth || this.maxWidth,
    };
    if (typeof text === "string") { params.text = text; }
    return this.request("zed/reflowComment", params);
  }

  async formatDocument(uri, text) {
    await this.initialize();
    const params = { textDocument: { uri } };
    if (typeof text === "string") { params.text = text; }
    return this.request("textDocument/formatting", params);
  }

  async hover(uri, line, character, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("textDocument/hover", { textDocument: { uri }, position: { line, character } });
  }

  async definition(uri, line, character, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("textDocument/definition", { textDocument: { uri }, position: { line, character } });
  }

  async completion(uri, line, character, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("textDocument/completion", { textDocument: { uri }, position: { line, character } });
  }

  async astSearch(params) {
    await this.initialize();
    return this.request("zed/astSearch", params || {});
  }

  async watchProbes(uri, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("zed/watchProbes", { textDocument: { uri } });
  }

  async livePatch(uri, fnName, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("zed/livePatch", { textDocument: { uri }, function: fnName });
  }

  async liveStatus() {
    await this.initialize();
    return this.request("zed/liveStatus", {});
  }

  async fastDevLink(uri, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("zed/fastDevLink", { textDocument: { uri } });
  }

  async shutdownAndExit() {
    if (!this.proc) { return; }
    const child = this.proc;
    const exited = new Promise((resolve) => child.once("exit", resolve));
    try {
      await this.request("shutdown", null);
      this.notify("exit", null);
      child.stdin.end();
      await exited;
    } catch (_) {
      child.kill();
    }
    this.proc = null;
    this.initialized = false;
    this.initPromise = null;
  }
}

class ZedMcpClient {
  constructor(binaryPath, options) {
    const opts = options || {};
    this.binaryPath = binaryPath || "zedc";
    this.root = opts.root || null;
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.rxText = "";
    this.initialized = false;
  }

  start() {
    if (this.proc) { return; }
    const args = ["mcp"];
    if (this.root) { args.push("--root", String(this.root)); }
    const spawnOpts = { stdio: ["pipe", "pipe", "ignore"] };
    if (this.cwd && isExistingDir(this.cwd)) { spawnOpts.cwd = this.cwd; }
    const child = spawn(this.binaryPath, args, spawnOpts);
    this.proc = child;
    child.stdout.setEncoding("utf8");
    child.stdout.on("data", (chunk) => this._onData(chunk));
    child.on("exit", () => this._rejectAll(new Error("zedc mcp exited")));
    child.on("error", (err) => this._rejectAll(err));
  }

  _onData(chunk) {
    this.rxText += chunk;
    let parsed;
    try { parsed = parseJsonLines(this.rxText); }
    catch (err) { this._rejectAll(err); return; }
    this.rxText = parsed.remainder;
    for (const msg of parsed.messages) {
      if (Object.prototype.hasOwnProperty.call(msg, "id") && this.pending.has(msg.id)) {
        const entry = this.pending.get(msg.id);
        this.pending.delete(msg.id);
        if (msg.error) { entry.reject(new Error(`MCP error ${msg.error.code}: ${msg.error.message}`)); }
        else { entry.resolve(msg.result); }
      }
    }
  }

  _rejectAll(err) {
    for (const entry of this.pending.values()) { entry.reject(err); }
    this.pending.clear();
    this.proc = null;
    this.initialized = false;
  }

  request(method, params) {
    this.start();
    const id = this.nextId++;
    const line = JSON.stringify({ jsonrpc: "2.0", id, method, params }) + "\n";
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.proc.stdin.write(line, "utf8");
    });
  }

  async initialize() {
    if (this.initialized) { return null; }
    const res = await this.request("initialize", {});
    this.initialized = true;
    return res;
  }

  async listTools() {
    await this.initialize();
    return this.request("tools/list", {});
  }

  async callTool(name, args) {
    await this.initialize();
    return this.request("tools/call", Object.assign({ name }, args || {}));
  }

  close() {
    if (!this.proc) { return; }
    const child = this.proc;
    this.proc = null;
    this.initialized = false;
    try { child.stdin.end(); } catch (_) { child.kill(); }
  }
}

function formatFileWithZedc(binaryPath, filePath, options) {
  const opts = options || {};
  const args = ["--format", filePath];
  if (opts.check) { args.push("--check"); }
  return new Promise((resolve) => {
    execFile(binaryPath || "zedc", args, { encoding: "utf8" }, (err, stdout, stderr) => {
      resolve({ ok: !err, stdout: stdout || "", stderr: stderr || (err ? err.message : "") });
    });
  });
}

module.exports = {
  DEFAULT_MAX_WIDTH,
  KNOWN_ZED_NOTIFICATIONS,
  MANIFEST_FILE,
  MAX_MANIFEST_ASCENT,
  ZedLspClient,
  ZedMcpClient,
  fileUriToFsPath,
  findNearestManifestRoot,
  formatFileWithZedc,
  frameMessage,
  fsPathToFileUri,
  parseFrames,
  parseJsonLines,
};
