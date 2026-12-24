//! Independent typing and ownership verification for UMP-8 unique-owner `Bytes`
//! builder and multi-byte little-endian primitives (`BytesWithCap`, `BytesPush*`,
//! `BytesAppendSlice`, `BytesSetAt`, `BytesShiftRange`, `BytesGet*`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_zir::{
    ModuleRcPlan, NodeId, NodeKind, PrimOp, StaticMemoryPlan, ValueId, ZirModule, ZirType,
};

/// Violation reported when a UMP-8 `Bytes*` node breaks typing, arity, or ownership rules.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BytesMutVerifyError {
    /// Offending ZIR node identifier.
    pub node: NodeId,
    /// Primitive opcode that failed verification.
    pub op: PrimOp,
    /// Human-readable reason for rejection.
    pub reason: &'static str,
}

impl fmt::Display for BytesMutVerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "bytes_mut verify failed at {:?} ({:?}): {}",
            self.node, self.op, self.reason
        )
    }
}

impl std::error::Error for BytesMutVerifyError {}

/// Returns `true` iff `op` is one of the 9 UMP-8 `Bytes` builder / LE primitives.
#[must_use]
pub const fn is_bytes_mut_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::BytesWithCap
            | PrimOp::BytesPush
            | PrimOp::BytesPushU32Le
            | PrimOp::BytesPushU64Le
            | PrimOp::BytesAppendSlice
            | PrimOp::BytesSetAt
            | PrimOp::BytesShiftRange
            | PrimOp::BytesGetU32Le
            | PrimOp::BytesGetU64Le
    )
}

/// Returns `true` iff `op` is one of the 6 linear CoW `Bytes` mutator primitives.
#[must_use]
pub const fn is_bytes_mut_cow_op(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::BytesPush
            | PrimOp::BytesPushU32Le
            | PrimOp::BytesPushU64Le
            | PrimOp::BytesAppendSlice
            | PrimOp::BytesSetAt
            | PrimOp::BytesShiftRange
    )
}

fn ty_allows_bytes(ty: &ZirType) -> bool {
    match ty {
        ZirType::Bytes | ZirType::Unknown => true,
        ZirType::Union(arms) => arms.iter().any(ty_allows_bytes),
        _ => false,
    }
}

fn ty_allows_int(ty: &ZirType) -> bool {
    match ty {
        ZirType::Int | ZirType::Unknown => true,
        ZirType::Union(arms) => arms.iter().any(ty_allows_int),
        _ => false,
    }
}

fn check_slot(module: &ZirModule, vid: ValueId, pred: fn(&ZirType) -> bool) -> bool {
    module.edge_fact(vid).is_none_or(|fact| pred(&fact.ty))
}

fn check_bytes_mut_node(
    module: &ZirModule,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    outs: &[ValueId],
    plan: Option<&StaticMemoryPlan>,
) -> Result<(), BytesMutVerifyError> {
    let err = |reason| BytesMutVerifyError {
        node: nid,
        op,
        reason,
    };
    let expected = match op {
        PrimOp::BytesWithCap => 1,
        PrimOp::BytesPush
        | PrimOp::BytesPushU32Le
        | PrimOp::BytesPushU64Le
        | PrimOp::BytesGetU32Le
        | PrimOp::BytesGetU64Le => 2,
        PrimOp::BytesSetAt => 3,
        PrimOp::BytesAppendSlice | PrimOp::BytesShiftRange => 4,
        _ => return Ok(()),
    };
    if ins.len() != expected || outs.len() != 1 {
        return Err(err("invalid operand or result arity"));
    }
    let ok_types = match op {
        PrimOp::BytesWithCap => {
            check_slot(module, ins[0], ty_allows_int)
                && check_slot(module, outs[0], ty_allows_bytes)
        }
        PrimOp::BytesPush | PrimOp::BytesPushU32Le | PrimOp::BytesPushU64Le => {
            check_slot(module, ins[0], ty_allows_bytes)
                && check_slot(module, ins[1], ty_allows_int)
                && check_slot(module, outs[0], ty_allows_bytes)
        }
        PrimOp::BytesAppendSlice => {
            check_slot(module, ins[0], ty_allows_bytes)
                && check_slot(module, ins[1], ty_allows_bytes)
                && check_slot(module, ins[2], ty_allows_int)
                && check_slot(module, ins[3], ty_allows_int)
                && check_slot(module, outs[0], ty_allows_bytes)
        }
        PrimOp::BytesSetAt => {
            check_slot(module, ins[0], ty_allows_bytes)
                && check_slot(module, ins[1], ty_allows_int)
                && check_slot(module, ins[2], ty_allows_int)
                && check_slot(module, outs[0], ty_allows_bytes)
        }
        PrimOp::BytesShiftRange => {
            check_slot(module, ins[0], ty_allows_bytes)
                && check_slot(module, ins[1], ty_allows_int)
                && check_slot(module, ins[2], ty_allows_int)
                && check_slot(module, ins[3], ty_allows_int)
                && check_slot(module, outs[0], ty_allows_bytes)
        }
        PrimOp::BytesGetU32Le | PrimOp::BytesGetU64Le => {
            check_slot(module, ins[0], ty_allows_bytes)
                && check_slot(module, ins[1], ty_allows_int)
                && check_slot(module, outs[0], ty_allows_int)
        }
        _ => true,
    };
    if !ok_types {
        return Err(err("operand or result type incompatible with Bytes primop"));
    }
    if let Some(p) = plan
        && !is_bytes_mut_cow_op(op)
        && p.node_elision(nid).elide_cow_check
    {
        return Err(err("elide_cow_check set on non-mutating Bytes primop"));
    }
    Ok(())
}

/// Independently verifies typing, arity, and CoW-elision ownership invariants for
/// every UMP-8 `Bytes*` primitive node in `module`.
///
/// # Errors
/// Returns [`BytesMutVerifyError`] on the first typing, arity, or ownership violation.
pub fn verify_bytes_mut_module(
    module: &ZirModule,
    _rc: Option<&ModuleRcPlan>,
    plan: Option<&StaticMemoryPlan>,
) -> Result<usize, BytesMutVerifyError> {
    let mut checked = 0usize;
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Prim(op) = node.kind else {
            continue;
        };
        if !is_bytes_mut_prim(op) {
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        check_bytes_mut_node(module, nid, op, ins, outs, plan)?;
        checked += 1;
    }
    Ok(checked)
}

#[cfg(test)]
#[path = "bytes_mut_verify_tests.rs"]
mod tests;
