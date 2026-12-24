"use strict";

const { execFile } = require("child_process");
const { findNearestManifestRoot } = require("./lspClient");

const WATCH_GLOB = "**/*.{zed,znb,zmd,manifest,pins,proof}";
const FILE_CHANGE_CREATED = 1;
const FILE_CHANGE_CHANGED = 2;
const FILE_CHANGE_DELETED = 3;

function runZedcCli(binaryPath, args, options) {
  const opts = options || {};
  const execOpts = { encoding: "utf8", maxBuffer: 4 * 1024 * 1024 };
  if (opts.cwd) {
    execOpts.cwd = opts.cwd;
  }
  if (typeof opts.timeoutMs === "number" && opts.timeoutMs > 0) {
    execOpts.timeout = opts.timeoutMs;
  }
  return new Promise((resolve) => {
    execFile(binaryPath || "zedc", args, execOpts, (err, stdout, stderr) => {
      resolve({
        ok: !err,
        code: err && typeof err.code === "number" ? err.code : err ? 1 : 0,
        stdout: stdout || "",
        stderr: stderr || (err ? err.message : ""),
        args: args.slice(),
      });
    });
  });
}

function queryAstMatchWithZedc(binaryPath, pattern, options) {
  const opts = options || {};
  const args = ["query", "--ast-match", String(pattern || ""), "--json"];
  if (opts.kind) { args.push("--kind", String(opts.kind)); }
  if (opts.root) { args.push("--root", String(opts.root)); }
  if (opts.slotsJson) { args.push("--slots-json", String(opts.slotsJson)); }
  if (opts.whereJson) { args.push("--where-json", String(opts.whereJson)); }
  if (opts.file) { args.push(String(opts.file)); }
  return runZedcCli(binaryPath, args, opts);
}

function auditProofWithZedc(binaryPath, targetPath, options) {
  const opts = options || {};
  const sub = opts.subcommand || "check";
  const args = ["proof", sub];
  if (targetPath) { args.push(String(targetPath)); }
  return runZedcCli(binaryPath, args, opts);
}

async function inspectCacheWithZedc(binaryPath, options) {
  const opts = options || {};
  const args = ["cache"];
  if (opts.action) { args.push(String(opts.action)); }
  const res = await runZedcCli(binaryPath, args, opts);
  if (!res.ok && /unrecognized subcommand 'cache'/i.test(res.stderr)) {
    return runZedcCli(binaryPath, ["info"], opts);
  }
  return res;
}

function buildOptAuditArgs(targetPath, options) {
  const opts = options || {};
  const args = ["opt-audit"];
  if (opts.pass) { args.push("--pass", String(opts.pass)); }
  if (opts.func) { args.push("--func", String(opts.func)); }
  if (typeof opts.maxFallbacks === "number" && opts.maxFallbacks >= 0) {
    args.push("--max-fallbacks", String(opts.maxFallbacks));
  }
  if (typeof opts.hotLimit === "number" && opts.hotLimit >= 0) {
    args.push("--hot-limit", String(opts.hotLimit));
  }
  if (opts.strict) { args.push("--strict"); }
  if (opts.json !== false) { args.push("--json"); }
  if (targetPath) { args.push(String(targetPath)); }
  return args;
}

function auditOptWithZedc(binaryPath, targetPath, options) {
  const opts = options || {};
  const args = buildOptAuditArgs(targetPath, opts);
  return runZedcCli(binaryPath, args, opts);
}

function buildRpDagWatchNotification(uri, changeType, affectedPackages) {
  return {
    jsonrpc: "2.0",
    method: "zed/rpDagChanged",
    params: {
      uri: String(uri),
      changeType,
      affectedPackages: Array.isArray(affectedPackages) ? affectedPackages.slice() : [],
    },
  };
}

function buildWatchedFilesNotification(changes) {
  return {
    jsonrpc: "2.0",
    method: "workspace/didChangeWatchedFiles",
    params: { changes: Array.isArray(changes) ? changes : [] },
  };
}

function registerRpDagFileWatcher(vs, getClient) {
  if (!vs || !vs.workspace || typeof vs.workspace.createFileSystemWatcher !== "function") {
    return null;
  }
  const watcher = vs.workspace.createFileSystemWatcher(WATCH_GLOB);
  const emitChange = (uriObj, changeType) => {
    if (!uriObj) { return; }
    const uri = typeof uriObj.toString === "function" ? uriObj.toString() : String(uriObj);
    const client = getClient();
    if (!client) { return; }
    if (typeof client.didChangeWatchedFiles === "function") {
      client.didChangeWatchedFiles([{ uri, type: changeType }]);
    }
    if (typeof client.notifyRpDagChanged === "function") {
      client.notifyRpDagChanged(uri, changeType, []);
    }
  };
  const subs = [watcher];
  if (typeof watcher.onDidCreate === "function") {
    subs.push(watcher.onDidCreate((u) => emitChange(u, FILE_CHANGE_CREATED)));
  }
  if (typeof watcher.onDidChange === "function") {
    subs.push(watcher.onDidChange((u) => emitChange(u, FILE_CHANGE_CHANGED)));
  }
  if (typeof watcher.onDidDelete === "function") {
    subs.push(watcher.onDidDelete((u) => emitChange(u, FILE_CHANGE_DELETED)));
  }
  return {
    dispose() {
      for (const s of subs) {
        if (s && typeof s.dispose === "function") { s.dispose(); }
      }
    },
  };
}

async function runAstSearchCommand(vs, getActiveClient, lspPath, patternArg) {
  let pattern = typeof patternArg === "string" ? patternArg : "";
  if (!pattern && vs.window && typeof vs.window.showInputBox === "function") {
    pattern = (await vs.window.showInputBox({
      prompt: "Enter Zed AST match pattern (e.g. $lhs + $rhs or ${tag:atom} -> @sentinel -1)",
      placeHolder: "$lhs + $rhs",
    })) || "";
  }
  if (!pattern.trim()) { return null; }
  const editor = vs.window && vs.window.activeTextEditor;
  const filePath = editor && editor.document && editor.document.uri && editor.document.uri.fsPath;
  const client = typeof getActiveClient === "function" ? getActiveClient() : null;
  if (client && client.initialized) {
    const req = { pattern: pattern.trim() };
    if (filePath) { req.file = filePath; }
    return client.astSearch(req);
  }
  const found = filePath ? findNearestManifestRoot(filePath) : null;
  const opts = filePath ? { file: filePath } : {};
  if (found) { opts.cwd = found.manifestDir; }
  return queryAstMatchWithZedc(lspPath, pattern.trim(), opts);
}

async function runProofAuditCommand(vs, lspPath, targetArg) {
  const editor = vs.window && vs.window.activeTextEditor;
  const target =
    typeof targetArg === "string"
      ? targetArg
      : editor && editor.document && editor.document.uri && editor.document.uri.fsPath;
  const found = target ? findNearestManifestRoot(target) : null;
  return auditProofWithZedc(lspPath, target || undefined, found ? { cwd: found.manifestDir } : {});
}

async function runCacheInspectCommand(lspPath, actionArg) {
  return inspectCacheWithZedc(lspPath, actionArg ? { action: String(actionArg) } : {});
}

async function runOptAuditCommand(vs, lspPath, targetOrOpts) {
  const opts = targetOrOpts && typeof targetOrOpts === "object" ? Object.assign({}, targetOrOpts) : {};
  const editor = vs && vs.window && vs.window.activeTextEditor;
  const target =
    typeof targetOrOpts === "string"
      ? targetOrOpts
      : typeof opts.target === "string"
        ? opts.target
        : editor && editor.document && editor.document.uri && editor.document.uri.fsPath;
  if (!opts.cwd && target) {
    const found = findNearestManifestRoot(target);
    if (found) { opts.cwd = found.manifestDir; }
  }
  return auditOptWithZedc(lspPath, target || undefined, opts);
}

module.exports = {
  FILE_CHANGE_CHANGED,
  FILE_CHANGE_CREATED,
  FILE_CHANGE_DELETED,
  WATCH_GLOB,
  auditOptWithZedc,
  auditProofWithZedc,
  buildOptAuditArgs,
  buildRpDagWatchNotification,
  buildWatchedFilesNotification,
  inspectCacheWithZedc,
  queryAstMatchWithZedc,
  registerRpDagFileWatcher,
  runAstSearchCommand,
  runCacheInspectCommand,
  runOptAuditCommand,
  runProofAuditCommand,
  runZedcCli,
};
