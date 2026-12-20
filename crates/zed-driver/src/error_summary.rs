//! Driver execution backend selector, aggregated error types, leak guard, and
//! check/run summaries extracted from `zed-driver`'s crate root.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_codegen::CodegenError;
use zed_diag::Diagnostic;
use zed_hash::ContentAddress;
use zed_kernel::KernelError;
use zed_opt::OptError;
use zed_rt::PortError;
use zed_stage::StageError;
use zed_syntax::SyntaxError;
use zed_verify::{Grade, VerifyError};

/// Execution backend selected for `zedc run`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunBackend {
    /// Compile and run natively via Cranelift JIT.
    Jit,
    /// Run in the trusted reference kernel interpreter.
    Interpreter,
}

/// Pipeline error aggregated cleanly from lower library layers.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DriverError {
    /// Lexical or syntax failure.
    #[error("syntax error: {0}")]
    Syntax(#[from] SyntaxError),
    /// Interleaved staging or elaboration error.
    #[error("staging error: {0}")]
    Stage(#[from] StageError),
    /// Optimization pass failure.
    #[error("optimization error: {0}")]
    Opt(#[from] OptError),
    /// Independent certificate verification failure.
    #[error("certificate verification failed: {0}")]
    Verify(#[from] VerifyError),
    /// Native code generation or linking error.
    #[error("codegen error: {0}")]
    Codegen(#[from] CodegenError),
    /// Reference kernel evaluation failure.
    #[error("kernel error: {0}")]
    Kernel(#[from] KernelError),
    /// Runtime port or replay log verification failure.
    #[error("port/replay error: {0}")]
    Port(#[from] PortError),
    /// Runtime heap or value conversion error.
    #[error("runtime error: {0}")]
    Runtime(String),
    /// Filesystem or subprocess I/O failure.
    #[error("I/O error: {0}")]
    Io(String),
    /// Compilation stopped due to one or more frontend/type/staging diagnostics.
    #[error("compilation failed with {error_count} error(s):\n{rendered}")]
    CompileFailed {
        /// Number of error diagnostics emitted.
        error_count: usize,
        /// Rendered diagnostic text.
        rendered: String,
    },
    /// Compiled unit lacked a runnable entry function (`main`).
    #[error("compiled module has no entry function")]
    MissingEntry,
    /// Native execution left unreleased RC heap objects.
    #[error("runtime RC heap leak detected ({live_objects} live object(s))")]
    HeapLeak {
        /// Number of leaked heap objects.
        live_objects: u64,
    },
    /// Differential oracle detected divergence between execution tiers.
    #[error("differential oracle mismatch at {stage}: expected `{expected}`, got `{actual}`")]
    OracleMismatch {
        /// Comparison stage identifier.
        stage: &'static str,
        /// Expected canonical value or invariant.
        expected: String,
        /// Observed value.
        actual: String,
    },
}

pub(crate) fn rt_err(err: impl std::fmt::Display) -> DriverError {
    DriverError::Runtime(err.to_string())
}

pub(crate) fn io_err(err: impl std::fmt::Display) -> DriverError {
    DriverError::Io(err.to_string())
}

pub(crate) fn check_zero_leaks(rt: &zed_rt::RtContext) -> Result<u64, DriverError> {
    if rt.heap.unique_poison_trips() != 0 {
        return Err(rt_err("poisoned-heap uniqueness violation"));
    }
    let live_objects = rt.heap.live_objects();
    if live_objects != 0 {
        return Err(DriverError::HeapLeak { live_objects });
    }
    Ok(0)
}

/// Summary produced by checking a source unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckSummary {
    /// Number of tokens scanned (excluding EOF).
    pub token_count: usize,
    /// Diagnostics emitted during checking.
    pub diagnostics: Vec<Diagnostic>,
}

/// Summary produced by optimizing, verifying, and JIT-executing a ZIR graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunSummary {
    /// Content address of the verified ZIR graph.
    pub address: ContentAddress,
    /// Verification grade returned by `zed-verify`.
    pub grade: Grade,
    /// Integer result returned by execution.
    pub result: i64,
}
