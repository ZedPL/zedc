"use strict";

const { spawn, execFile } = require("child_process");
const fs = require("fs");
const path = require("path");
const { StringDecoder } = require("string_decoder");
const { fileURLToPath, pathToFileURL } = require("url");

const DEFAULT_MAX_WIDTH = 110;
const DEFAULT_REQUEST_TIMEOUT_MS = 30000;
const DEFAULT_SHUTDOWN_TIMEOUT_MS = 5000;
const DEFAULT_MAX_STDERR_BYTES = 16384;
const MCP_PROTOCOL_VERSION = "2024-11-05";
const SUPPORTED_MCP_PROTOCOL_VERSIONS = Object.freeze([
  "2024-11-05",
  "2025-03-26",
  "2025-06-18",
]);
const MANIFEST_FILE = "zed.manifest";
const MAX_MANIFEST_ASCENT = 16;

function normalizePositiveInt(value, fallback) {
  return typeof value === "number" && Number.isFinite(value) && value > 0
    ? Math.floor(value)
    : fallback;
}

function appendBoundedStderr(session, chunk, maxBytes, onStderr) {
  const rawBuf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk || ""), "utf8");
  if (rawBuf.length === 0) { return; }
  const prev = Buffer.isBuffer(session.stderrBuf) ? session.stderrBuf : Buffer.alloc(0);
  let combined = prev.length > 0 ? Buffer.concat([prev, rawBuf]) : rawBuf;
  if (combined.length > maxBytes) {
    let cut = combined.length - maxBytes;
    while (cut < combined.length && (combined[cut] & 0xc0) === 0x80) { cut += 1; }
    combined = Buffer.from(combined.subarray(cut));
  }
  session.stderrBuf = combined;
  session.stderrText = combined.toString("utf8");
  if (typeof onStderr === "function") {
    try { onStderr(rawBuf.toString("utf8")); } catch (_) {}
  }
}

function validateRpcMessage(msg) {
  if (!msg || typeof msg !== "object" || Array.isArray(msg)) {
    throw new Error("Invalid JSON-RPC message: expected object");
  }
  return msg;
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

function isChildExited(child) {
  if (!child) { return true; }
  return (child.exitCode !== null && child.exitCode !== undefined)
    || (child.signalCode !== null && child.signalCode !== undefined);
}

function waitForChildExit(child, timeoutMs, unrefTimer) {
  if (isChildExited(child)) {
    return { promise: Promise.resolve(true), cancel() {} };
  }
  let settled = false;
  let timer = null;
  let onDone = null;
  const promise = new Promise((resolve) => {
    onDone = () => {
      if (settled) { return; }
      settled = true;
      if (timer) { clearTimeout(timer); }
      resolve(true);
    };
    timer = setTimeout(() => {
      if (settled) { return; }
      settled = true;
      if (typeof child.removeListener === "function") { child.removeListener("exit", onDone); }
      resolve(false);
    }, timeoutMs);
    if (unrefTimer && typeof timer.unref === "function") { timer.unref(); }
    if (typeof child.once === "function") { child.once("exit", onDone); }
  });
  return {
    promise,
    ref() {
      if (!settled && timer && typeof timer.ref === "function") { timer.ref(); }
    },
    cancel() {
      if (settled) { return; }
      settled = true;
      if (timer) { clearTimeout(timer); }
      if (onDone && typeof child.removeListener === "function") {
        child.removeListener("exit", onDone);
      }
    },
  };
}

async function terminateChildBounded(child, graceMs, unrefTimer, onWait) {
  if (!child || isChildExited(child)) { return; }
  const grace = normalizePositiveInt(graceMs, DEFAULT_SHUTDOWN_TIMEOUT_MS);
  try {
    if (child.stdin && !child.stdin.destroyed && typeof child.stdin.end === "function") {
      child.stdin.end();
    }
  } catch (_) {}
  if (isChildExited(child)) { return; }
  const wait = waitForChildExit(child, grace, Boolean(unrefTimer));
  if (typeof onWait === "function") { onWait(wait); }
  try {
    if (typeof child.kill === "function") { child.kill("SIGTERM"); }
  } catch (_) {}
  const exited = await wait.promise;
  if (!exited && !isChildExited(child)) {
    try {
      if (typeof child.kill === "function") { child.kill("SIGKILL"); }
    } catch (_) {}
  }
}

function writeToChildStdin(child, data, encoding, onWriteError) {
  const reportErr = (err) => {
    const e = err instanceof Error ? err : new Error(String(err));
    if (typeof onWriteError === "function") { onWriteError(e); }
  };
  if (!child || !child.stdin || child.stdin.destroyed || child.stdin.writableEnded) {
    reportErr(new Error("Child stdin is closed"));
    return false;
  }
  const cb = (err) => { if (err) { reportErr(err); } };
  try {
    if (encoding) { child.stdin.write(data, encoding, cb); }
    else { child.stdin.write(data, cb); }
    return true;
  } catch (err) {
    reportErr(err);
    return false;
  }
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
    if (contentLen < 0 || !Number.isSafeInteger(contentLen)) {
      throw new Error("Invalid or missing Content-Length header");
    }
    const bodyStart = sepIdx + sepLen;
    const bodyEnd = bodyStart + contentLen;
    if (bodyEnd > buffer.length) { break; }
    messages.push(validateRpcMessage(JSON.parse(buffer.subarray(bodyStart, bodyEnd).toString("utf8"))));
    offset = bodyEnd;
  }
  return {
    messages,
    remainder: offset === 0 ? buffer : Buffer.from(buffer.subarray(offset)),
  };
}

function parseJsonLines(text) {
  const messages = [];
  const n = text.length;
  let i = 0;
  while (i < n) {
    while (i < n && /\s/.test(text[i])) { i += 1; }
    if (i >= n) { return { messages, remainder: "" }; }
    const start = i;
    const nl = text.indexOf("\n", i);
    if (text[i] !== "{") {
      if (nl === -1) { return { messages, remainder: text.slice(start) }; }
      const bad = text.slice(start, nl).trim();
      messages.push(validateRpcMessage(JSON.parse(bad)));
      i = nl + 1;
      continue;
    }
    const limit = nl === -1 ? n : nl;
    let depth = 0;
    let inStr = false;
    let esc = false;
    let end = -1;
    for (let j = i; j < limit; j += 1) {
      const ch = text[j];
      if (inStr) {
        if (esc) { esc = false; }
        else if (ch === "\\") { esc = true; }
        else if (ch === '"') { inStr = false; }
      } else if (ch === '"') {
        inStr = true;
      } else if (ch === "{") {
        depth += 1;
      } else if (ch === "}") {
        depth -= 1;
        if (depth === 0) { end = j + 1; break; }
      }
    }
    if (end === -1) {
      if (nl !== -1) {
        // Complete newline-terminated line with malformed/unclosed JSON: fail fast.
        messages.push(validateRpcMessage(JSON.parse(text.slice(start, nl).trim())));
        i = nl + 1;
        continue;
      }
      return { messages, remainder: text.slice(start) };
    }
    messages.push(validateRpcMessage(JSON.parse(text.slice(start, end))));
    i = end;
  }
  return { messages, remainder: "" };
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
    this._tearingDownSession = null;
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
    return this._session ? this._session.stderrText : this._lastStderr;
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
      stderrBuf: Buffer.alloc(0),
      stderrText: "",
      initialized: false,
      deferredNotifications: [],
      initPromise: null,
      teardownPromise: null,
      closed: false,
      exited: false,
      cleanupListeners: null,
    };
    this.proc = child;
    this._session = session;
    this._tearingDownSession = null;
    this._lastStderr = "";
    this.initialized = false;
    this.initPromise = null;

    const onStdinError = (err) => {
      if (session.closed || this._session !== session) { return; }
      this._rejectSession(session, err, { terminate: true });
    };
    const onStdoutError = (err) => {
      if (session.closed || this._session !== session) { return; }
      this._rejectSession(session, err, { terminate: true });
    };
    const onStderrError = () => {};
    const onStdout = (chunk) => this._onSessionData(session, chunk);
    const onStderr = (chunk) => {
      if (session.closed || this._session !== session) { return; }
      appendBoundedStderr(session, chunk, this.maxStderrBytes, this.onStderr);
      this._lastStderr = session.stderrText;
    };
    const onExit = (code, signal) => {
      session.exited = true;
      const detail = signal ? `signal ${signal}` : `code ${code}`;
      this._rejectSession(session, new Error(`zedc lsp exited (${detail})`));
    };
    const onError = (err) => {
      if (session.closed || this._session !== session) { return; }
      if (err && err.code === "ENOENT" && !this.spawnWarned && this.onSpawnError) {
        this.spawnWarned = true;
        this.onSpawnError(err, this.binaryPath);
      }
      this._rejectSession(session, err, { terminate: true });
    };

    if (child.stdin && typeof child.stdin.on === "function") { child.stdin.on("error", onStdinError); }
    if (child.stdout && typeof child.stdout.on === "function") {
      child.stdout.on("data", onStdout);
      child.stdout.on("error", onStdoutError);
    }
    if (child.stderr && typeof child.stderr.on === "function") {
      child.stderr.on("data", onStderr);
      child.stderr.on("error", onStderrError);
    }
    child.on("exit", onExit);
    child.on("error", onError);

    session.cleanupListeners = () => {
      if (child.stdout && typeof child.stdout.removeListener === "function") {
        child.stdout.removeListener("data", onStdout);
      }
      if (child.stderr && typeof child.stderr.removeListener === "function") {
        child.stderr.removeListener("data", onStderr);
      }
      if (typeof child.removeListener === "function") {
        child.removeListener("exit", onExit);
      }
    };
  }

  _onSessionData(session, chunk) {
    if (session.closed || this._session !== session) { return; }
    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk || ""), "utf8");
    session.rxBuffer = Buffer.concat([session.rxBuffer, buf]);
    let parsed;
    try {
      parsed = parseFrames(session.rxBuffer);
    } catch (err) {
      this._rejectSession(session, err, { terminate: true });
      return;
    }
    session.rxBuffer = parsed.remainder;
    for (const msg of parsed.messages) {
      if (session.closed || this._session !== session) { break; }
      this._dispatchMessage(msg, session.pending);
    }
  }

  _onData(chunk) {
    if (this._session) {
      this._onSessionData(this._session, chunk);
      return;
    }
    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(String(chunk || ""), "utf8");
    this._fallbackRxBuffer = Buffer.concat([this._fallbackRxBuffer, buf]);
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

  _rejectSession(session, err, opts) {
    if (!session || session.closed) { return; }
    session.closed = true;
    if (typeof session.cleanupListeners === "function") { session.cleanupListeners(); }
    const isCurrent = this._session === session;
    if (isCurrent) {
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
    if (opts && opts.terminate && !session.exited && !session.teardownPromise) {
      const graceMs = normalizePositiveInt(opts.graceMs, this.shutdownTimeoutMs);
      if (isCurrent) { this._tearingDownSession = session; }
      session.teardownPromise = terminateChildBounded(session.child, graceMs, true, (w) => {
        session._teardownWait = w;
      })
        .catch(() => {})
        .finally(() => {
          session._teardownWait = null;
          if (this._tearingDownSession === session) { this._tearingDownSession = null; }
        });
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
    if (session && session.closed) {
      return Promise.reject(
        attachStderrDiagnostics(
          new Error(`LSP session is closed before sending '${method}'`),
          session.stderrText
        )
      );
    }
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
      writeToChildStdin(child, frameMessage(payload), null, (writeErr) => {
        if (session && !session.closed) {
          this._rejectSession(session, writeErr, { terminate: true });
        }
        if (pendingMap.has(id)) {
          pendingMap.delete(id);
          clearTimeout(timer);
          const stderrText = session ? session.stderrText : this._lastStderr;
          reject(attachStderrDiagnostics(writeErr, stderrText));
        }
      });
    });
  }

  request(method, params, options) {
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    return this._requestOnTarget(this.proc, session, method, params, options);
  }

  _notifyOnTarget(child, session, method, params) {
    return writeToChildStdin(
      child,
      frameMessage({ jsonrpc: "2.0", method, params }),
      null,
      (writeErr) => {
        if (session) { this._rejectSession(session, writeErr, { terminate: true }); }
      }
    );
  }

  notify(method, params) {
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    if (session && !session.initialized && method !== "initialized" && method !== "exit") {
      session.deferredNotifications.push({ method, params });
      this.initialize().catch(() => {});
      return;
    }
    this._notifyOnTarget(this.proc, session, method, params);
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
    if (this.initialized && this.proc) { return Promise.resolve(null); }
    this.start();
    const child = this.proc;
    const session = this._session && this._session.child === child ? this._session : null;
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
    const p = this._requestOnTarget(child, session, "initialize", initParams).then((res) => {
      if (session && (session.closed || this._session !== session)) {
        throw new Error("LSP session closed during initialize");
      }
      const okNotify = this._notifyOnTarget(child, session, "initialized", {});
      if (!okNotify || (session && (session.closed || this._session !== session))) {
        throw attachStderrDiagnostics(
          new Error("Failed to send LSP initialized notification"),
          session ? session.stderrText : this._lastStderr
        );
      }
      if (session) { session.initialized = true; }
      if (!session || this._session === session) { this.initialized = true; }
      const pending = this.workspaceFolders.filter(
        (f) => f && f.uri && !this.sentWorkspaceFolderUris.has(f.uri)
      );
      if (pending.length > 0 && this.proc === child && (!session || !session.closed)) {
        for (const f of pending) { this.sentWorkspaceFolderUris.add(f.uri); }
        this._notifyOnTarget(child, session, "workspace/didChangeWorkspaceFolders", {
          event: { added: pending, removed: [] },
        });
      }
      if (session) {
        for (const event of session.deferredNotifications) {
          if (session.closed) { break; }
          this._notifyOnTarget(child, session, event.method, event.params);
        }
        session.deferredNotifications.length = 0;
      }
      return res;
    }).catch((err) => {
      if (session && session.deferredNotifications.length) {
        this._rejectSession(session, err, { terminate: true });
      }
      if (session) { session.initPromise = null; }
      if (!session || this._session === session) { this.initPromise = null; }
      throw err;
    });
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

  async documentSymbols(uri, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("textDocument/documentSymbol", { textDocument: { uri } });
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

  shutdownAndExit(timeoutMs) {
    const session = this._session && this._session.child === this.proc ? this._session : null;
    if (session && session.teardownPromise) {
      if (session._teardownWait && typeof session._teardownWait.ref === "function") {
        session._teardownWait.ref();
      }
      return session.teardownPromise;
    }
    if (!this.proc) {
      if (this._tearingDownSession && this._tearingDownSession.teardownPromise) {
        if (this._tearingDownSession._teardownWait
            && typeof this._tearingDownSession._teardownWait.ref === "function") {
          this._tearingDownSession._teardownWait.ref();
        }
        return this._tearingDownSession.teardownPromise;
      }
      return Promise.resolve();
    }
    const child = this.proc;
    const deadline = normalizePositiveInt(timeoutMs, this.shutdownTimeoutMs);
    const reqBudget = Math.max(10, Math.floor(deadline * 0.5));
    const runTeardown = async () => {
      const t0 = Date.now();
      let sawExit = isChildExited(child) || Boolean(session && session.exited);
      const onEarlyExit = () => { sawExit = true; };
      if (!sawExit && typeof child.once === "function") { child.once("exit", onEarlyExit); }
      let exitedCleanly = false;
      try {
        await this._requestOnTarget(child, session, "shutdown", null, { timeoutMs: reqBudget });
        if (child.stdin && !child.stdin.destroyed) {
          writeToChildStdin(child, frameMessage({ jsonrpc: "2.0", method: "exit", params: null }), null);
          try { child.stdin.end(); } catch (_) {}
        }
        if (session) {
          this._rejectSession(session, new Error("zedc lsp shut down"));
        } else if (this.proc === child) {
          this.proc = null;
          this.initialized = false;
          this.initPromise = null;
        }
        if (sawExit || isChildExited(child)) {
          exitedCleanly = true;
        } else {
          const remaining = Math.max(10, deadline - (Date.now() - t0));
          const exitGrace = Math.max(10, Math.floor(remaining * 0.45));
          const postWait = waitForChildExit(child, exitGrace);
          exitedCleanly = await postWait.promise;
          postWait.cancel();
        }
      } catch (_) {
        exitedCleanly = sawExit || isChildExited(child);
      } finally {
        if (typeof child.removeListener === "function") { child.removeListener("exit", onEarlyExit); }
      }
      if (session) {
        this._rejectSession(session, new Error("zedc lsp shut down"));
      } else if (this.proc === child) {
        this.proc = null;
        this.initialized = false;
        this.initPromise = null;
      }
      if (!exitedCleanly && !sawExit && !(session && session.exited) && !isChildExited(child)) {
        const killGrace = Math.max(10, deadline - (Date.now() - t0));
        await terminateChildBounded(child, killGrace);
      }
      if (this._tearingDownSession === session) { this._tearingDownSession = null; }
    };
    const p = runTeardown();
    if (session) {
      session.teardownPromise = p;
      this._tearingDownSession = session;
    }
    return p;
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
    this.requestedProtocolVersion = typeof opts.protocolVersion === "string" && opts.protocolVersion.length > 0
      ? opts.protocolVersion
      : MCP_PROTOCOL_VERSION;
    this.supportedProtocolVersions = Array.isArray(opts.supportedProtocolVersions) && opts.supportedProtocolVersions.length > 0
      ? opts.supportedProtocolVersions.slice()
      : SUPPORTED_MCP_PROTOCOL_VERSIONS.slice();
    this.clientCapabilities = opts.capabilities && typeof opts.capabilities === "object"
      ? opts.capabilities
      : {};
    this.proc = null;
    this._session = null;
    this._tearingDownSession = null;
    this._lastStderr = "";
    this.nextId = 1;
    this._fallbackPending = new Map();
    this._fallbackRxText = "";
    this._fallbackRxDecoder = new StringDecoder("utf8");
    this.initialized = false;
    this.initPromise = null;
    this.protocolVersion = null;
    this.serverCapabilities = null;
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
    return this._session ? this._session.stderrText : this._lastStderr;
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
      rxDecoder: new StringDecoder("utf8"),
      stderrBuf: Buffer.alloc(0),
      stderrText: "",
      initialized: false,
      initPromise: null,
      protocolVersion: null,
      serverCapabilities: null,
      teardownPromise: null,
      closed: false,
      exited: false,
      cleanupListeners: null,
    };
    this.proc = child;
    this._session = session;
    this._tearingDownSession = null;
    this._lastStderr = "";
    this.initialized = false;
    this.initPromise = null;
    this.protocolVersion = null;
    this.serverCapabilities = null;

    if (child.stdout && typeof child.stdout.setEncoding === "function") {
      child.stdout.setEncoding("utf8");
    }
    const onStdinError = (err) => {
      if (session.closed || this._session !== session) { return; }
      this._rejectSession(session, err, { terminate: true });
    };
    const onStdoutError = (err) => {
      if (session.closed || this._session !== session) { return; }
      this._rejectSession(session, err, { terminate: true });
    };
    const onStderrError = () => {};
    const onStdout = (chunk) => this._onSessionData(session, chunk);
    const onStderr = (chunk) => {
      if (session.closed || this._session !== session) { return; }
      appendBoundedStderr(session, chunk, this.maxStderrBytes, this.onStderr);
      this._lastStderr = session.stderrText;
    };
    const onExit = (code, signal) => {
      session.exited = true;
      const detail = signal ? `signal ${signal}` : `code ${code}`;
      this._rejectSession(session, new Error(`zedc mcp exited (${detail})`));
    };
    const onError = (err) => {
      if (session.closed || this._session !== session) { return; }
      this._rejectSession(session, err, { terminate: true });
    };

    if (child.stdin && typeof child.stdin.on === "function") { child.stdin.on("error", onStdinError); }
    if (child.stdout && typeof child.stdout.on === "function") {
      child.stdout.on("data", onStdout);
      child.stdout.on("error", onStdoutError);
    }
    if (child.stderr && typeof child.stderr.on === "function") {
      child.stderr.on("data", onStderr);
      child.stderr.on("error", onStderrError);
    }
    child.on("exit", onExit);
    child.on("error", onError);

    session.cleanupListeners = () => {
      if (child.stdout && typeof child.stdout.removeListener === "function") {
        child.stdout.removeListener("data", onStdout);
      }
      if (child.stderr && typeof child.stderr.removeListener === "function") {
        child.stderr.removeListener("data", onStderr);
      }
      if (typeof child.removeListener === "function") {
        child.removeListener("exit", onExit);
      }
    };
  }

  _dispatchMessages(messages, pendingMap, session) {
    for (const msg of messages) {
      if (session && (session.closed || this._session !== session)) { break; }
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
    session.rxText += Buffer.isBuffer(chunk) ? session.rxDecoder.write(chunk) : String(chunk);
    let parsed;
    try { parsed = parseJsonLines(session.rxText); }
    catch (err) { this._rejectSession(session, err, { terminate: true }); return; }
    session.rxText = parsed.remainder;
    this._dispatchMessages(parsed.messages, session.pending, session);
  }

  _onData(chunk) {
    if (this._session) {
      this._onSessionData(this._session, chunk);
      return;
    }
    this._fallbackRxText += Buffer.isBuffer(chunk) ? this._fallbackRxDecoder.write(chunk) : String(chunk);
    let parsed;
    try { parsed = parseJsonLines(this._fallbackRxText); }
    catch (err) { this._rejectAll(err); return; }
    this._fallbackRxText = parsed.remainder;
    this._dispatchMessages(parsed.messages, this._fallbackPending);
  }

  _rejectSession(session, err, opts) {
    if (!session || session.closed) { return; }
    session.closed = true;
    if (typeof session.cleanupListeners === "function") { session.cleanupListeners(); }
    const isCurrent = this._session === session;
    if (isCurrent) {
      this._lastStderr = session.stderrText;
    }
    const finalErr = attachStderrDiagnostics(err, session.stderrText);
    for (const entry of session.pending.values()) {
      if (entry.timer) { clearTimeout(entry.timer); }
      entry.reject(finalErr);
    }
    session.pending.clear();
    session.rxText = "";
    session.rxDecoder = new StringDecoder("utf8");
    session.initialized = false;
    session.initPromise = null;
    session.protocolVersion = null;
    session.serverCapabilities = null;
    if (isCurrent) {
      this._session = null;
      this.proc = null;
      this.initialized = false;
      this.initPromise = null;
      this.protocolVersion = null;
      this.serverCapabilities = null;
    }
    if (opts && opts.terminate && !session.exited && !session.teardownPromise) {
      const graceMs = normalizePositiveInt(opts.graceMs, this.shutdownTimeoutMs);
      if (isCurrent) { this._tearingDownSession = session; }
      session.teardownPromise = terminateChildBounded(session.child, graceMs, true, (w) => {
        session._teardownWait = w;
      })
        .catch(() => {})
        .finally(() => {
          session._teardownWait = null;
          if (this._tearingDownSession === session) { this._tearingDownSession = null; }
        });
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
    this._fallbackRxDecoder = new StringDecoder("utf8");
    this.proc = null;
    this.initialized = false;
    this.initPromise = null;
    this.protocolVersion = null;
    this.serverCapabilities = null;
  }

  _requestOnTarget(child, session, method, params, options) {
    if (session && session.closed) {
      return Promise.reject(
        attachStderrDiagnostics(
          new Error(`MCP session is closed before sending '${method}'`),
          session.stderrText
        )
      );
    }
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
      writeToChildStdin(child, line, "utf8", (writeErr) => {
        if (session && !session.closed) {
          this._rejectSession(session, writeErr, { terminate: true });
        }
        if (pendingMap.has(id)) {
          pendingMap.delete(id);
          clearTimeout(timer);
          const stderrText = session ? session.stderrText : this._lastStderr;
          reject(attachStderrDiagnostics(writeErr, stderrText));
        }
      });
    });
  }

  request(method, params, options) {
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    return this._requestOnTarget(this.proc, session, method, params, options);
  }

  _notifyOnTarget(child, session, method, params) {
    const payload = { jsonrpc: "2.0", method };
    if (params !== undefined) { payload.params = params; }
    return writeToChildStdin(child, JSON.stringify(payload) + "\n", "utf8", (writeErr) => {
      if (session) { this._rejectSession(session, writeErr, { terminate: true }); }
    });
  }

  notify(method, params) {
    this.start();
    const session = this._session && this._session.child === this.proc ? this._session : null;
    this._notifyOnTarget(this.proc, session, method, params);
  }

  initialize() {
    if (this.initialized && this.proc) { return Promise.resolve(null); }
    this.start();
    const child = this.proc;
    const session = this._session && this._session.child === child ? this._session : null;
    const activePromise = session ? session.initPromise : this.initPromise;
    if (activePromise) { return activePromise; }

    const initParams = {
      protocolVersion: this.requestedProtocolVersion,
      capabilities: this.clientCapabilities,
      clientInfo: { name: "zed-vscode", version: require("../package.json").version },
    };
    const p = this._requestOnTarget(child, session, "initialize", initParams).then((res) => {
      if (session && (session.closed || this._session !== session)) {
        throw new Error("MCP session closed during initialize");
      }
      const negotiatedVersion = res && typeof res.protocolVersion === "string"
        ? res.protocolVersion
        : null;
      if (!negotiatedVersion || !this.supportedProtocolVersions.includes(negotiatedVersion)) {
        throw new Error(`Unsupported MCP protocolVersion: ${String(negotiatedVersion)}`);
      }
      const serverCaps = res && res.capabilities && typeof res.capabilities === "object"
        ? res.capabilities
        : {};
      const okNotify = this._notifyOnTarget(child, session, "notifications/initialized", {});
      if (!okNotify) {
        throw new Error("Failed to send MCP notifications/initialized");
      }
      if (session) {
        session.protocolVersion = negotiatedVersion;
        session.serverCapabilities = serverCaps;
        session.initialized = true;
      }
      this.protocolVersion = negotiatedVersion;
      this.serverCapabilities = serverCaps;
      this.initialized = true;
      return res;
    }).catch((err) => {
      if (session) { session.initPromise = null; }
      if (!session || this._session === session) { this.initPromise = null; }
      throw err;
    });
    if (session) { session.initPromise = p; }
    this.initPromise = p;
    return p;
  }

  async listTools() {
    await this.initialize();
    if (!this.initialized || !this.proc) { await this.initialize(); }
    return this.request("tools/list", {});
  }

  async callTool(name, args) {
    await this.initialize();
    if (!this.initialized || !this.proc) { await this.initialize(); }
    const safeArgs = args && typeof args === "object" && !Array.isArray(args) ? args : {};
    return this.request("tools/call", { name, arguments: safeArgs });
  }

  close(timeoutMs) {
    const session = this._session && this._session.child === this.proc ? this._session : null;
    if (session && session.teardownPromise) {
      if (session._teardownWait && typeof session._teardownWait.ref === "function") {
        session._teardownWait.ref();
      }
      return session.teardownPromise;
    }
    if (!this.proc) {
      if (this._tearingDownSession && this._tearingDownSession.teardownPromise) {
        if (this._tearingDownSession._teardownWait
            && typeof this._tearingDownSession._teardownWait.ref === "function") {
          this._tearingDownSession._teardownWait.ref();
        }
        return this._tearingDownSession.teardownPromise;
      }
      return Promise.resolve();
    }
    const child = this.proc;
    const deadline = normalizePositiveInt(timeoutMs, this.shutdownTimeoutMs);
    const eofGrace = Math.max(10, Math.floor(deadline * 0.5));
    const killGrace = Math.max(10, deadline - eofGrace);
    const runClose = async () => {
      if (session) {
        this._rejectSession(session, new Error("zedc mcp closed"));
      } else if (this.proc === child) {
        this.proc = null;
        this.initialized = false;
        this.initPromise = null;
      }
      const exitWait = waitForChildExit(child, eofGrace);
      try {
        if (child.stdin && !child.stdin.destroyed && typeof child.stdin.end === "function") {
          child.stdin.end();
        }
      } catch (_) {}
      const exited = await exitWait.promise;
      exitWait.cancel();
      if (!exited && !(session && session.exited) && !isChildExited(child)) {
        await terminateChildBounded(child, killGrace);
      }
      if (this._tearingDownSession === session) { this._tearingDownSession = null; }
    };
    const p = runClose();
    if (session) {
      session.teardownPromise = p;
      this._tearingDownSession = session;
    }
    return p;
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
  SUPPORTED_MCP_PROTOCOL_VERSIONS,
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
