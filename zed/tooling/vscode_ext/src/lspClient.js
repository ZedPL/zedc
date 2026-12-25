"use strict";

const { spawn, execFile } = require("child_process");
const fs = require("fs");
const path = require("path");
const { fileURLToPath, pathToFileURL } = require("url");

const DEFAULT_MAX_WIDTH = 110;
const DEFAULT_REQUEST_TIMEOUT_MS = 30000;
const DEFAULT_SHUTDOWN_TIMEOUT_MS = 5000;
const DEFAULT_MAX_STDERR_BYTES = 16384;
const MCP_PROTOCOL_VERSION = "2024-11-05";
const MANIFEST_FILE = "zed.manifest";
const MAX_MANIFEST_ASCENT = 16;

function normalizePositiveInt(value, fallback) {
  return typeof value === "number" && Number.isFinite(value) && value > 0
    ? Math.floor(value)
    : fallback;
}

function appendBoundedStderr(session, chunk, maxBytes, onStderr) {
  const text = Buffer.isBuffer(chunk) ? chunk.toString("utf8") : String(chunk || "");
  if (text.length === 0) { return; }
  let combined = session.stderrText + text;
  if (combined.length > maxBytes) {
    combined = combined.slice(combined.length - maxBytes);
  }
  session.stderrText = combined;
  if (typeof onStderr === "function") {
    try { onStderr(text); } catch (_) {}
  }
}

function attachStderrDiagnostics(err, stderrText) {
  const base = err instanceof Error ? err : new Error(String(err));
  const trimmed = typeof stderrText === "string" ? stderrText.trim() : "";
  if (trimmed.length === 0) { return base; }
  const snippet = trimmed.length > 512 ? trimmed.slice(trimmed.length - 512) : trimmed;
  if (!base.message.includes(snippet)) {
    const wrapped = new Error(`${base.message} (stderr: ${snippet})`);
    if (base.code) { wrapped.code = base.code; }
    wrapped.stderr = trimmed;
    return wrapped;
  }
  base.stderr = trimmed;
  return base;
}

function waitForChildExit(child, timeoutMs) {
  if (!child || child.exitCode !== null && child.exitCode !== undefined) {
    return Promise.resolve(true);
  }
  return new Promise((resolve) => {
    let settled = false;
    const onDone = () => {
      if (settled) { return; }
      settled = true;
      clearTimeout(timer);
      resolve(true);
    };
    const timer = setTimeout(() => {
      if (settled) { return; }
      settled = true;
      if (typeof child.removeListener === "function") { child.removeListener("exit", onDone); }
      resolve(false);
    }, timeoutMs);
    if (typeof child.once === "function") { child.once("exit", onDone); }
  });
}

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
    this.onStderr = typeof opts.onStderr === "function" ? opts.onStderr : null;
    this.spawnFn = typeof opts.spawn === "function" ? opts.spawn : spawn;
    this.requestTimeoutMs = normalizePositiveInt(opts.requestTimeoutMs, DEFAULT_REQUEST_TIMEOUT_MS);
    this.shutdownTimeoutMs = normalizePositiveInt(opts.shutdownTimeoutMs, DEFAULT_SHUTDOWN_TIMEOUT_MS);
    this.maxStderrBytes = normalizePositiveInt(opts.maxStderrBytes, DEFAULT_MAX_STDERR_BYTES);
    this.spawnWarned = false;
    this.openDocs = new Set();
    this.docTexts = new Map();
    this.docVersions = new Map();
    this.manifestRootsByDoc = new Map();
    this.sentWorkspaceFolderUris = new Set();
    this.proc = null;
    this._session = null;
    this._lastStderr = "";
    this.nextId = 1;
    this._fallbackPending = new Map();
    this.notificationHandlers = new Map();
    this._fallbackRxBuffer = Buffer.alloc(0);
    this.initialized = false;
    this.initPromise = null;
  }

  get pending() {
    return this._session ? this._session.pending : this._fallbackPending;
  }

  get rxBuffer() {
    return this._session ? this._session.rxBuffer : this._fallbackRxBuffer;
  }

  set rxBuffer(buf) {
    if (this._session) { this._session.rxBuffer = buf; }
    else { this._fallbackRxBuffer = buf; }
  }

  getStderrDiagnostics() {
    if (this._session && this._session.stderrText.length > 0) {
      return this._session.stderrText;
    }
    return this._lastStderr;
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
    const spawnOpts = { stdio: ["pipe", "pipe", "pipe"] };
    if (this.cwd && isExistingDir(this.cwd)) { spawnOpts.cwd = this.cwd; }
    const child = this.spawnFn(this.binaryPath, args, spawnOpts);
    const session = {
      child,
      pending: new Map(),
      rxBuffer: Buffer.alloc(0),
      stderrText: "",
      initialized: false,
      initPromise: null,
      closed: false,
      cleanupListeners: null,
    };
    this.proc = child;
    this._session = session;
    this.initialized = false;
    this.initPromise = null;

    const onStdinError = () => {};
    const onStderrError = () => {};
    const onStdout = (chunk) => this._onSessionData(session, chunk);
    const onStderr = (chunk) => {
      if (session.closed || this._session !== session) { return; }
      appendBoundedStderr(session, chunk, this.maxStderrBytes, this.onStderr);
      this._lastStderr = session.stderrText;
    };
    const onExit = (code, signal) => {
      const detail = signal ? `signal ${signal}` : `code ${code}`;
      this._rejectSession(session, new Error(`zedc lsp exited (${detail})`));
    };
    const onError = (err) => {
      if (session.closed || this._session !== session) { return; }
      if (err && err.code === "ENOENT" && !this.spawnWarned && this.onSpawnError) {
        this.spawnWarned = true;
        this.onSpawnError(err, this.binaryPath);
      }
      this._rejectSession(session, err);
    };

    if (child.stdin && typeof child.stdin.on === "function") { child.stdin.on("error", onStdinError); }
    if (child.stdout && typeof child.stdout.on === "function") { child.stdout.on("data", onStdout); }
    if (child.stderr && typeof child.stderr.on === "function") {
      child.stderr.on("data", onStderr);
      child.stderr.on("error", onStderrError);
    }
    child.on("exit", onExit);
    child.on("error", onError);

    session.cleanupListeners = () => {
      if (child.stdin && typeof child.stdin.removeListener === "function") {
        child.stdin.removeListener("error", onStdinError);
      }
      if (child.stdout && typeof child.stdout.removeListener === "function") {
        child.stdout.removeListener("data", onStdout);
      }
      if (child.stderr && typeof child.stderr.removeListener === "function") {
        child.stderr.removeListener("data", onStderr);
        child.stderr.removeListener("error", onStderrError);
      }
      if (typeof child.removeListener === "function") {
        child.removeListener("exit", onExit);
      }
    };
  }

  _onSessionData(session, chunk) {
    if (session.closed || this._session !== session) { return; }
    session.rxBuffer = Buffer.concat([session.rxBuffer, chunk]);
    let parsed;
    try {
      parsed = parseFrames(session.rxBuffer);
    } catch (err) {
      this._rejectSession(session, err);
      return;
    }
    session.rxBuffer = parsed.remainder;
    for (const msg of parsed.messages) { this._dispatchMessage(msg, session.pending); }
  }

  _onData(chunk) {
    if (this._session) {
      this._onSessionData(this._session, chunk);
      return;
    }
    this._fallbackRxBuffer = Buffer.concat([this._fallbackRxBuffer, chunk]);
    let parsed;
    try {
      parsed = parseFrames(this._fallbackRxBuffer);
    } catch (err) {
      this._rejectAll(err);
      return;
    }
    this._fallbackRxBuffer = parsed.remainder;
    for (const msg of parsed.messages) { this._dispatchMessage(msg, this._fallbackPending); }
  }

  _dispatchMessage(msg, pendingMap) {
    const map = pendingMap || this.pending;
    if (Object.prototype.hasOwnProperty.call(msg, "id") && map.has(msg.id)) {
      const entry = map.get(msg.id);
      map.delete(msg.id);
      if (entry.timer) { clearTimeout(entry.timer); }
      if (msg.error) { entry.reject(new Error(`LSP error ${msg.error.code}: ${msg.error.message}`)); }
      else { entry.resolve(msg.result); }
      return;
    }
    if (typeof msg.method === "string") {
      const handlers = this.notificationHandlers.get(msg.method);
      if (handlers) { for (const fn of handlers) { fn(msg.params); } }
    }
  }

  _rejectSession(session, err) {
    if (!session || session.closed) { return; }
    session.closed = true;
    if (typeof session.cleanupListeners === "function") { session.cleanupListeners(); }
    const isCurrent = this._session === session;
    if (session.stderrText.length > 0 && (isCurrent || !this._session)) {
      this._lastStderr = session.stderrText;
    }
    const finalErr = attachStderrDiagnostics(err, session.stderrText);
    for (const entry of session.pending.values()) {
      if (entry.timer) { clearTimeout(entry.timer); }
      entry.reject(finalErr);
    }
    session.pending.clear();
    session.rxBuffer = Buffer.alloc(0);
    session.initialized = false;
    session.initPromise = null;
    if (isCurrent) {
      this._session = null;
      this.proc = null;
      this.initialized = false;
      this.initPromise = null;
      this.openDocs.clear();
      this.docTexts.clear();
      this.docVersions.clear();
      this.manifestRootsByDoc.clear();
      this.sentWorkspaceFolderUris.clear();
    }
  }

  _rejectAll(err) {
    if (this._session) {
      this._rejectSession(this._session, err);
      return;
    }
    const finalErr = attachStderrDiagnostics(err, this._lastStderr);
    for (const entry of this._fallbackPending.values()) {
      if (entry.timer) { clearTimeout(entry.timer); }
      entry.reject(finalErr);
    }
    this._fallbackPending.clear();
    this.proc = null;
    this.initialized = false;
    this.initPromise = null;
    this._fallbackRxBuffer = Buffer.alloc(0);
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

  _requestOnTarget(child, session, method, params, options) {
    const id = this.nextId++;
    const payload = { jsonrpc: "2.0", id, method, params };
    const pendingMap = session ? session.pending : this._fallbackPending;
    const timeoutMs = normalizePositiveInt(
      options && options.timeoutMs,
      this.requestTimeoutMs
    );
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        if (!pendingMap.has(id)) { return; }
        pendingMap.delete(id);
        const stderrText = session ? session.stderrText : this._lastStderr;
        reject(
          attachStderrDiagnostics(
            new Error(`LSP request '${method}' timed out after ${timeoutMs}ms`),
            stderrText
          )
        );
      }, timeoutMs);
      pendingMap.set(id, { resolve, reject, timer });
      try {
        child.stdin.write(frameMessage(payload));
      } catch (writeErr) {
        pendingMap.delete(id);
        clearTimeout(timer);
        reject(writeErr);
      }
    });
  }

  request(method, params, options) {
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    return this._requestOnTarget(this.proc, session, method, params, options);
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
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    const activePromise = session ? session.initPromise : this.initPromise;
    if (activePromise) { return activePromise; }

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
    const p = this._requestOnTarget(this.proc, session, "initialize", initParams).then(
      (res) => {
        if (session && (session.closed || this._session !== session)) { return res; }
        this.notify("initialized", {});
        if (session) { session.initialized = true; }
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
      (err) => {
        if (session) { session.initPromise = null; }
        if (!session || this._session === session) { this.initPromise = null; }
        throw err;
      }
    );
    if (session) { session.initPromise = p; }
    this.initPromise = p;
    return p;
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

  async shutdownAndExit(timeoutMs) {
    if (!this.proc) { return; }
    const child = this.proc;
    const session = this._session && this._session.child === child ? this._session : null;
    const deadline = normalizePositiveInt(timeoutMs, this.shutdownTimeoutMs);
    const exitWait = waitForChildExit(child, deadline);
    let exitedCleanly = false;
    try {
      await this._requestOnTarget(child, session, "shutdown", null, { timeoutMs: deadline });
      if (child.stdin && !child.stdin.destroyed) {
        child.stdin.write(frameMessage({ jsonrpc: "2.0", method: "exit", params: null }));
        child.stdin.end();
      }
      exitedCleanly = await exitWait;
    } catch (_) {
      exitedCleanly = false;
    }
    if (!exitedCleanly) {
      try { child.kill("SIGKILL"); } catch (_) {}
    }
    if (session) {
      this._rejectSession(session, new Error("zedc lsp shut down"));
    } else if (this.proc === child) {
      this.proc = null;
      this.initialized = false;
      this.initPromise = null;
    }
  }
}

class ZedMcpClient {
  constructor(binaryPath, options) {
    const opts = options || {};
    this.binaryPath = binaryPath || "zedc";
    this.root = opts.root || null;
    this.cwd = typeof opts.cwd === "string" && isExistingDir(opts.cwd) ? opts.cwd : null;
    this.onStderr = typeof opts.onStderr === "function" ? opts.onStderr : null;
    this.spawnFn = typeof opts.spawn === "function" ? opts.spawn : spawn;
    this.requestTimeoutMs = normalizePositiveInt(opts.requestTimeoutMs, DEFAULT_REQUEST_TIMEOUT_MS);
    this.shutdownTimeoutMs = normalizePositiveInt(opts.shutdownTimeoutMs, DEFAULT_SHUTDOWN_TIMEOUT_MS);
    this.maxStderrBytes = normalizePositiveInt(opts.maxStderrBytes, DEFAULT_MAX_STDERR_BYTES);
    this.proc = null;
    this._session = null;
    this._lastStderr = "";
    this.nextId = 1;
    this._fallbackPending = new Map();
    this._fallbackRxText = "";
    this.initialized = false;
    this.initPromise = null;
  }

  get pending() {
    return this._session ? this._session.pending : this._fallbackPending;
  }

  get rxText() {
    return this._session ? this._session.rxText : this._fallbackRxText;
  }

  set rxText(text) {
    if (this._session) { this._session.rxText = text; }
    else { this._fallbackRxText = text; }
  }

  getStderrDiagnostics() {
    if (this._session && this._session.stderrText.length > 0) {
      return this._session.stderrText;
    }
    return this._lastStderr;
  }

  start() {
    if (this.proc) { return; }
    const args = ["mcp"];
    if (this.root) { args.push("--root", String(this.root)); }
    const spawnOpts = { stdio: ["pipe", "pipe", "pipe"] };
    if (this.cwd && isExistingDir(this.cwd)) { spawnOpts.cwd = this.cwd; }
    const child = this.spawnFn(this.binaryPath, args, spawnOpts);
    const session = {
      child,
      pending: new Map(),
      rxText: "",
      stderrText: "",
      initialized: false,
      initPromise: null,
      closed: false,
      cleanupListeners: null,
    };
    this.proc = child;
    this._session = session;
    this.initialized = false;
    this.initPromise = null;

    if (child.stdout && typeof child.stdout.setEncoding === "function") {
      child.stdout.setEncoding("utf8");
    }
    const onStdinError = () => {};
    const onStderrError = () => {};
    const onStdout = (chunk) => this._onSessionData(session, chunk);
    const onStderr = (chunk) => {
      if (session.closed || this._session !== session) { return; }
      appendBoundedStderr(session, chunk, this.maxStderrBytes, this.onStderr);
      this._lastStderr = session.stderrText;
    };
    const onExit = (code, signal) => {
      const detail = signal ? `signal ${signal}` : `code ${code}`;
      this._rejectSession(session, new Error(`zedc mcp exited (${detail})`));
    };
    const onError = (err) => {
      if (session.closed || this._session !== session) { return; }
      this._rejectSession(session, err);
    };

    if (child.stdin && typeof child.stdin.on === "function") { child.stdin.on("error", onStdinError); }
    if (child.stdout && typeof child.stdout.on === "function") { child.stdout.on("data", onStdout); }
    if (child.stderr && typeof child.stderr.on === "function") {
      child.stderr.on("data", onStderr);
      child.stderr.on("error", onStderrError);
    }
    child.on("exit", onExit);
    child.on("error", onError);

    session.cleanupListeners = () => {
      if (child.stdin && typeof child.stdin.removeListener === "function") {
        child.stdin.removeListener("error", onStdinError);
      }
      if (child.stdout && typeof child.stdout.removeListener === "function") {
        child.stdout.removeListener("data", onStdout);
      }
      if (child.stderr && typeof child.stderr.removeListener === "function") {
        child.stderr.removeListener("data", onStderr);
        child.stderr.removeListener("error", onStderrError);
      }
      if (typeof child.removeListener === "function") {
        child.removeListener("exit", onExit);
      }
    };
  }

  _dispatchMessages(messages, pendingMap) {
    for (const msg of messages) {
      if (Object.prototype.hasOwnProperty.call(msg, "id") && pendingMap.has(msg.id)) {
        const entry = pendingMap.get(msg.id);
        pendingMap.delete(msg.id);
        if (entry.timer) { clearTimeout(entry.timer); }
        if (msg.error) { entry.reject(new Error(`MCP error ${msg.error.code}: ${msg.error.message}`)); }
        else { entry.resolve(msg.result); }
      }
    }
  }

  _onSessionData(session, chunk) {
    if (session.closed || this._session !== session) { return; }
    session.rxText += Buffer.isBuffer(chunk) ? chunk.toString("utf8") : String(chunk);
    let parsed;
    try { parsed = parseJsonLines(session.rxText); }
    catch (err) { this._rejectSession(session, err); return; }
    session.rxText = parsed.remainder;
    this._dispatchMessages(parsed.messages, session.pending);
  }

  _onData(chunk) {
    if (this._session) {
      this._onSessionData(this._session, chunk);
      return;
    }
    this._fallbackRxText += Buffer.isBuffer(chunk) ? chunk.toString("utf8") : String(chunk);
    let parsed;
    try { parsed = parseJsonLines(this._fallbackRxText); }
    catch (err) { this._rejectAll(err); return; }
    this._fallbackRxText = parsed.remainder;
    this._dispatchMessages(parsed.messages, this._fallbackPending);
  }

  _rejectSession(session, err) {
    if (!session || session.closed) { return; }
    session.closed = true;
    if (typeof session.cleanupListeners === "function") { session.cleanupListeners(); }
    const isCurrent = this._session === session;
    if (session.stderrText.length > 0 && (isCurrent || !this._session)) {
      this._lastStderr = session.stderrText;
    }
    const finalErr = attachStderrDiagnostics(err, session.stderrText);
    for (const entry of session.pending.values()) {
      if (entry.timer) { clearTimeout(entry.timer); }
      entry.reject(finalErr);
    }
    session.pending.clear();
    session.rxText = "";
    session.initialized = false;
    session.initPromise = null;
    if (isCurrent) {
      this._session = null;
      this.proc = null;
      this.initialized = false;
      this.initPromise = null;
    }
  }

  _rejectAll(err) {
    if (this._session) {
      this._rejectSession(this._session, err);
      return;
    }
    const finalErr = attachStderrDiagnostics(err, this._lastStderr);
    for (const entry of this._fallbackPending.values()) {
      if (entry.timer) { clearTimeout(entry.timer); }
      entry.reject(finalErr);
    }
    this._fallbackPending.clear();
    this._fallbackRxText = "";
    this.proc = null;
    this.initialized = false;
    this.initPromise = null;
  }

  _requestOnTarget(child, session, method, params, options) {
    const id = this.nextId++;
    const line = JSON.stringify({ jsonrpc: "2.0", id, method, params }) + "\n";
    const pendingMap = session ? session.pending : this._fallbackPending;
    const timeoutMs = normalizePositiveInt(
      options && options.timeoutMs,
      this.requestTimeoutMs
    );
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        if (!pendingMap.has(id)) { return; }
        pendingMap.delete(id);
        const stderrText = session ? session.stderrText : this._lastStderr;
        reject(
          attachStderrDiagnostics(
            new Error(`MCP request '${method}' timed out after ${timeoutMs}ms`),
            stderrText
          )
        );
      }, timeoutMs);
      pendingMap.set(id, { resolve, reject, timer });
      try {
        child.stdin.write(line, "utf8");
      } catch (writeErr) {
        pendingMap.delete(id);
        clearTimeout(timer);
        reject(writeErr);
      }
    });
  }

  request(method, params, options) {
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    return this._requestOnTarget(this.proc, session, method, params, options);
  }

  notify(method, params) {
    this.start();
    const payload = { jsonrpc: "2.0", method };
    if (params !== undefined) { payload.params = params; }
    this.proc.stdin.write(JSON.stringify(payload) + "\n", "utf8");
  }

  initialize() {
    if (this.initialized) { return Promise.resolve(null); }
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    const activePromise = session ? session.initPromise : this.initPromise;
    if (activePromise) { return activePromise; }

    const initParams = {
      protocolVersion: MCP_PROTOCOL_VERSION,
      capabilities: {},
      clientInfo: { name: "zed-vscode", version: "0.9.0" },
    };
    const p = this._requestOnTarget(this.proc, session, "initialize", initParams).then(
      (res) => {
        if (session && (session.closed || this._session !== session)) { return res; }
        this.notify("notifications/initialized", {});
        if (session) { session.initialized = true; }
        this.initialized = true;
        return res;
      },
      (err) => {
        if (session) { session.initPromise = null; }
        if (!session || this._session === session) { this.initPromise = null; }
        throw err;
      }
    );
    if (session) { session.initPromise = p; }
    this.initPromise = p;
    return p;
  }

  async listTools() {
    await this.initialize();
    return this.request("tools/list", {});
  }

  async callTool(name, args) {
    await this.initialize();
    const safeArgs = args && typeof args === "object" && !Array.isArray(args) ? args : {};
    return this.request("tools/call", { name, arguments: safeArgs });
  }

  async close(timeoutMs) {
    if (!this.proc) { return; }
    const child = this.proc;
    const session = this._session && this._session.child === child ? this._session : null;
    const deadline = normalizePositiveInt(timeoutMs, this.shutdownTimeoutMs);
    if (session) {
      this._rejectSession(session, new Error("zedc mcp closed"));
    } else if (this.proc === child) {
      this.proc = null;
      this.initialized = false;
      this.initPromise = null;
    }
    const exitWait = waitForChildExit(child, deadline);
    try {
      if (child.stdin && !child.stdin.destroyed) { child.stdin.end(); }
    } catch (_) {
      try { child.kill("SIGKILL"); } catch (_e) {}
      return;
    }
    const exited = await exitWait;
    if (!exited) {
      try { child.kill("SIGKILL"); } catch (_) {}
    }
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
  DEFAULT_MAX_STDERR_BYTES,
  DEFAULT_MAX_WIDTH,
  DEFAULT_REQUEST_TIMEOUT_MS,
  DEFAULT_SHUTDOWN_TIMEOUT_MS,
  KNOWN_ZED_NOTIFICATIONS,
  MANIFEST_FILE,
  MAX_MANIFEST_ASCENT,
  MCP_PROTOCOL_VERSION,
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
