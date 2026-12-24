//! Portable non-Linux (macOS & Windows) process host backend for [`super::ProcHost`]
//! (`#![forbid(unsafe_code)]`).
//!
//! Spawns executables directly without a shell, translates Unix-structured paths on
//! Windows via [`crate::win_path::unix_to_host_path`], captures `stdout`/`stderr`
//! concurrently with cumulative byte budgets to prevent pipe deadlock, enforces
//! optional timeouts, and reaps children cleanly on drop.

#![forbid(unsafe_code)]

use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use crate::heap::RtHeap;
use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};
use crate::port_cap::{PortCaps, PortError, grants_contain_canonical, pre_canonicalize_grants};
use crate::port_types::retry_on_eintr;
use crate::win_path::unix_to_host_path;

use super::registry::{ProcResourceTable, RegisteredProcHandle};
use super::types::{
    ExitCode, KillPolicy, ProcError, ProcStatus, RunOutput, SpawnSpec, map_proc_res,
};

/// Owned live child process handle on non-Linux hosts (`macOS` / `Windows`).
#[derive(Debug)]
pub struct ChildHandle {
    pid: i32,
    kill_policy: KillPolicy,
    child: Child,
    reaped: bool,
    status: Option<ProcStatus>,
}

impl ChildHandle {
    /// Returns the child's OS process ID.
    #[must_use]
    pub const fn pid(&self) -> i32 {
        self.pid
    }

    /// Returns `true` iff the child has already been reaped.
    #[must_use]
    pub const fn is_reaped(&self) -> bool {
        self.reaped
    }

    /// Returns `true` iff the child process has not yet been reaped.
    #[must_use]
    pub fn pgroup_alive(&self) -> bool {
        !self.reaped
    }

    /// Writes `bytes` to the child's `stdin` pipe and closes `stdin`.
    pub fn write_and_close_stdin(&mut self, bytes: &[u8]) -> Result<(), ProcError> {
        if let Some(mut stdin) = self.child.stdin.take() {
            let res = retry_on_eintr(|| stdin.write_all(bytes))
                .and_then(|()| retry_on_eintr(|| stdin.flush()));
            map_proc_res(res, "proc.stdin", "stdin")?;
        }
        Ok(())
    }

    /// Performs a non-blocking exit check.
    pub fn try_wait(&mut self) -> Result<Option<ProcStatus>, ProcError> {
        if let Some(st) = self.status {
            return Ok(Some(st));
        }
        let maybe = map_proc_res(self.child.try_wait(), "proc.try_wait", "child")?;
        if let Some(exit) = maybe {
            let st = convert_exit_status(exit);
            self.reaped = true;
            self.status = Some(st);
            return Ok(Some(st));
        }
        Ok(None)
    }

    /// Waits for the child to exit cleanly, reaping it without zombies.
    pub fn wait(&mut self) -> Result<ProcStatus, ProcError> {
        if let Some(st) = self.status {
            return Ok(st);
        }
        self.child.stdin.take();
        let exit = map_proc_res(self.child.wait(), "proc.wait", "child")?;
        let st = convert_exit_status(exit);
        self.reaped = true;
        self.status = Some(st);
        Ok(st)
    }

    /// Terminates and synchronously reaps the child process.
    pub fn stop(&mut self) -> ProcStatus {
        self.child.stdin.take();
        self.child.stdout.take();
        self.child.stderr.take();
        if let Some(st) = self.status {
            return st;
        }
        let _ = self.kill_policy;
        let _ = self.child.kill();
        let st = match self.child.wait() {
            Ok(exit) => convert_exit_status(exit),
            Err(_) => ProcStatus::Signal(9),
        };
        self.reaped = true;
        self.status = Some(st);
        st
    }
}

impl Drop for ChildHandle {
    fn drop(&mut self) {
        if !self.reaped {
            let _ = self.stop();
        }
    }
}

/// Capability-checked sandboxed process host enforcing [`PortCaps::proc_spawn`].
#[derive(Clone, Debug)]
pub struct ProcHost {
    caps: PortCaps,
    canon_read_grants: Vec<PathBuf>,
}

impl ProcHost {
    /// Creates a process host enforcing `caps` and pinning canonical read grants for `cwd`.
    #[must_use]
    pub fn new(caps: PortCaps) -> Self {
        let canon_read_grants = pre_canonicalize_grants(&caps.read_paths);
        Self {
            caps,
            canon_read_grants,
        }
    }

    /// Returns the active capability descriptor.
    #[must_use]
    pub const fn caps(&self) -> &PortCaps {
        &self.caps
    }

    /// Spawns a capability-checked child process directly (without a shell).
    pub fn spawn(&self, spec: &SpawnSpec) -> Result<ChildHandle, ProcError> {
        if matches!(spec.kill_policy, KillPolicy::Term { grace_ns: 0, .. }) {
            return Err(ProcError::InvalidGrace);
        }
        let env_keys: Vec<&str> = spec.env.keys().map(String::as_str).collect();
        let norm_exec = match self.caps.check_proc_spawn(&spec.executable, &env_keys) {
            Ok(exec) => exec,
            Err(err) => return Err(map_spawn_cap_err(&spec.executable, err)),
        };
        let host_exec = unix_to_host_path(&norm_exec)
            .map_err(|err| map_spawn_cap_err(&spec.executable, err))?;
        let mut cmd = Command::new(&host_exec);
        cmd.args(&spec.args)
            .env_clear()
            .envs(&spec.env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if let Some(cwd) = &spec.cwd {
            cmd.current_dir(self.validate_cwd(cwd)?);
        }
        let child = map_proc_res(cmd.spawn(), "proc.spawn", &norm_exec)?;
        let pid = child.id() as i32;
        Ok(ChildHandle {
            pid,
            kill_policy: spec.kill_policy,
            child,
            reaped: false,
            status: None,
        })
    }

    fn validate_cwd(&self, cwd: &str) -> Result<PathBuf, ProcError> {
        let Ok(norm_cwd) = self.caps.check_read_path(cwd) else {
            return Err(ProcError::PermissionDenied {
                capability: "fs.read",
                target: cwd.to_owned(),
            });
        };
        let host_cwd = unix_to_host_path(&norm_cwd).map_err(|_| ProcError::PermissionDenied {
            capability: "fs.read",
            target: norm_cwd.clone(),
        })?;
        let canon_cwd = map_proc_res(std::fs::canonicalize(&host_cwd), "proc.cwd", &norm_cwd)?;
        if !grants_contain_canonical(&self.canon_read_grants, &canon_cwd) {
            return Err(ProcError::PermissionDenied {
                capability: "fs.read",
                target: norm_cwd,
            });
        }
        Ok(canon_cwd)
    }

    /// Spawns a child and immediately registers it in `table` + `registry` with DAG `deps`.
    pub fn spawn_registered(
        &self,
        spec: &SpawnSpec,
        deps: &[ResourceId],
        table: &mut ProcResourceTable,
        registry: &mut ResourceFinalizerRegistry<ProcResourceTable>,
    ) -> Result<RegisteredProcHandle, ProcError> {
        let child = self.spawn(spec)?;
        table.register_child(child, deps, registry)
    }

    /// Runs a child to completion with optional `stdin_bytes`, capturing bounded `stdout` and
    /// `stderr` concurrently without pipe deadlock.
    pub fn run(
        &self,
        spec: &SpawnSpec,
        stdin_bytes: Option<&[u8]>,
        heap: Option<&RtHeap>,
    ) -> Result<RunOutput, ProcError> {
        let budget = match (
            spec.max_output_bytes,
            heap.and_then(RtHeap::remaining_budget),
        ) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        let mut handle = self.spawn(spec)?;
        let start = Instant::now();
        let stdin_pipe = handle.child.stdin.take();
        let stdout_pipe = handle.child.stdout.take();
        let stderr_pipe = handle.child.stderr.take();
        let stdin_owned = stdin_bytes.unwrap_or(&[]).to_vec();
        let shared_total = Arc::new(AtomicUsize::new(0));
        let budget_hit = Arc::new(AtomicBool::new(false));

        let stdin_thr = (!stdin_owned.is_empty()).then(|| {
            thread::spawn(move || {
                if let Some(mut s) = stdin_pipe {
                    let _ = s.write_all(&stdin_owned);
                    let _ = s.flush();
                }
            })
        });
        let out_total = Arc::clone(&shared_total);
        let out_hit = Arc::clone(&budget_hit);
        let out_thr =
            thread::spawn(move || read_pipe_bounded(stdout_pipe, budget, &out_total, &out_hit));
        let err_total = Arc::clone(&shared_total);
        let err_hit = Arc::clone(&budget_hit);
        let err_thr =
            thread::spawn(move || read_pipe_bounded(stderr_pipe, budget, &err_total, &err_hit));

        let mut timed_out = false;
        let status = if let Some(limit_ns) = spec.timeout_ns {
            let deadline = Duration::from_nanos(limit_ns);
            loop {
                if budget_hit.load(Ordering::Acquire) {
                    let _ = handle.stop();
                    break ProcStatus::Signal(9);
                }
                if let Some(st) = handle.try_wait()? {
                    break st;
                }
                if start.elapsed() >= deadline {
                    timed_out = true;
                    let _ = handle.stop();
                    break ProcStatus::Timeout;
                }
                thread::sleep(Duration::from_millis(2));
            }
        } else {
            loop {
                if budget_hit.load(Ordering::Acquire) {
                    let _ = handle.stop();
                    break ProcStatus::Signal(9);
                }
                if let Some(st) = handle.try_wait()? {
                    break st;
                }
                thread::sleep(Duration::from_millis(2));
            }
        };

        if let Some(t) = stdin_thr {
            let _ = t.join();
        }
        let stdout = out_thr
            .join()
            .unwrap_or_else(|_| Ok(Vec::new()))
            .unwrap_or_default();
        let stderr = err_thr
            .join()
            .unwrap_or_else(|_| Ok(Vec::new()))
            .unwrap_or_default();

        if budget_hit.load(Ordering::Acquire)
            && let Some(limit) = budget
        {
            return Err(ProcError::BudgetExceeded {
                bytes: shared_total.load(Ordering::Acquire),
                limit,
            });
        }
        Ok(RunOutput {
            stdout,
            stderr,
            status: if timed_out {
                ProcStatus::Timeout
            } else {
                status
            },
        })
    }
}

fn read_pipe_bounded<R: Read>(
    pipe: Option<R>,
    budget: Option<usize>,
    total: &AtomicUsize,
    hit: &AtomicBool,
) -> io::Result<Vec<u8>> {
    let Some(mut reader) = pipe else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    let mut buf = [0u8; 8192];
    loop {
        if hit.load(Ordering::Acquire) {
            break;
        }
        let n = match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        let new_total = total.fetch_add(n, Ordering::AcqRel).saturating_add(n);
        if let Some(limit) = budget
            && new_total > limit
        {
            hit.store(true, Ordering::Release);
            break;
        }
        out.extend_from_slice(&buf[..n]);
    }
    Ok(out)
}

fn convert_exit_status(status: ExitStatus) -> ProcStatus {
    if status.success() {
        return ProcStatus::Ok;
    }
    if let Some(code) = status.code() {
        let clamped = u8::try_from(code & 0xff).unwrap_or(1);
        return if clamped == 0 {
            ProcStatus::Ok
        } else {
            ProcStatus::Exit(ExitCode::from_u8(clamped))
        };
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            return ProcStatus::Signal(sig);
        }
    }
    ProcStatus::Exit(ExitCode::UNHANDLED_FAILURE)
}

fn map_spawn_cap_err(executable: &str, err: PortError) -> ProcError {
    match err {
        PortError::PermissionDenied { capability, target } => {
            ProcError::PermissionDenied { capability, target }
        }
        _ => ProcError::PermissionDenied {
            capability: "proc.spawn",
            target: executable.to_owned(),
        },
    }
}
