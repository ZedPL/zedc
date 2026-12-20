//! Reference kernel evaluation for UMP-8 unique-owner `Bytes` builder and
//! multi-byte little-endian primitives (`BytesWithCap`, `BytesPush*`,
//! `BytesAppendSlice`, `BytesSetAt`, `BytesShiftRange`, `BytesGet*`).

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::error::{BuiltinAtoms, KernelError};
use crate::family::FamilyArena;
use crate::term::Prim;
use crate::value::{Value, merge_failure_atoms};

fn take_n<const N: usize>(args: Vec<Value>, _prim: Prim) -> Result<[Value; N], KernelError> {
    let got = args.len();
    args.try_into()
        .map_err(|_| KernelError::ArityMismatch { expected: N, got })
}

fn is_bytes(families: &FamilyArena, v: &Value) -> bool {
    matches!(v, Value::Bytes(_))
        || matches!(v, Value::Lazy(fid) if families.pbytes_root(*fid).is_some())
}

fn propagate(
    prim: Prim,
    checks: &[(&Value, bool)],
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut found = Vec::new();
    for &(v, ok) in checks {
        if v.is_atom() {
            found.push(v.clone());
        } else if !ok {
            return Err(KernelError::TypeMismatch { prim });
        }
    }
    Ok(merge_failure_atoms(found, atoms))
}

fn extract_bytes_vec(
    families: &FamilyArena,
    val: Value,
    prim: Prim,
) -> Result<Vec<u8>, KernelError> {
    match val {
        Value::Bytes(ref raw) => Ok(raw.clone()),
        Value::Lazy(fid) => families
            .pbytes_root(fid)
            .map(|root| families.pbytes.to_vec(root))
            .ok_or(KernelError::TypeMismatch { prim }),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn expect_int(val: &Value, prim: Prim) -> Result<&Int, KernelError> {
    match val {
        Value::Int(n) => Ok(n),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn int_to_usize(n: &Int) -> Option<usize> {
    n.to_u64().and_then(|v| usize::try_from(v).ok())
}

fn int_to_byte(n: &Int) -> Option<u8> {
    n.to_u32().and_then(|v| u8::try_from(v).ok())
}

/// Evaluates the 9 UMP-8 `Bytes` builder and multi-byte LE primitives.
pub(crate) fn eval_bytes_mut_prim(
    families: &FamilyArena,
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match prim {
        Prim::BytesWithCap => eval_with_cap(args, atoms),
        Prim::BytesPush | Prim::BytesPushU32Le | Prim::BytesPushU64Le => {
            eval_push(families, prim, args, atoms)
        }
        Prim::BytesAppendSlice => eval_append_slice(families, args, atoms),
        Prim::BytesSetAt => eval_set_at(families, args, atoms),
        Prim::BytesShiftRange => eval_shift_range(families, args, atoms),
        Prim::BytesGetU32Le => eval_get_le::<4>(families, prim, args, atoms),
        Prim::BytesGetU64Le => eval_get_le::<8>(families, prim, args, atoms),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn eval_with_cap(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::BytesWithCap;
    let [cap_v] = take_n::<1>(args, prim)?;
    if cap_v.is_atom() {
        return propagate(prim, &[(&cap_v, matches!(cap_v, Value::Int(_)))], atoms);
    }
    let cap = expect_int(&cap_v, prim)?;
    if cap.to_u32().is_none() {
        return Ok(Value::atom(atoms.out_of_bounds));
    }
    Ok(Value::Bytes(Vec::new()))
}

fn eval_push(
    families: &FamilyArena,
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let [bs, val] = take_n::<2>(args, prim)?;
    if bs.is_atom() || val.is_atom() {
        return propagate(
            prim,
            &[
                (&bs, is_bytes(families, &bs)),
                (&val, matches!(val, Value::Int(_))),
            ],
            atoms,
        );
    }
    let mut out = extract_bytes_vec(families, bs, prim)?;
    let n = expect_int(&val, prim)?;
    match prim {
        Prim::BytesPush => {
            let Some(b) = int_to_byte(n) else {
                return Ok(Value::atom(atoms.out_of_bounds));
            };
            out.push(b);
        }
        Prim::BytesPushU32Le => {
            let Some(v) = n.to_u32() else {
                return Ok(Value::atom(atoms.out_of_bounds));
            };
            out.extend_from_slice(&v.to_le_bytes());
        }
        _ => {
            let Some(v) = n.to_u64() else {
                return Ok(Value::atom(atoms.out_of_bounds));
            };
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    Ok(Value::Bytes(out))
}

fn eval_append_slice(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::BytesAppendSlice;
    let [dst, src, start_v, end_v] = take_n::<4>(args, prim)?;
    if dst.is_atom() || src.is_atom() || start_v.is_atom() || end_v.is_atom() {
        return propagate(
            Prim::BytesAppendSlice,
            &[
                (&dst, is_bytes(families, &dst)),
                (&src, is_bytes(families, &src)),
                (&start_v, matches!(start_v, Value::Int(_))),
                (&end_v, matches!(end_v, Value::Int(_))),
            ],
            atoms,
        );
    }
    let mut out = extract_bytes_vec(families, dst, prim)?;
    let src_bytes = extract_bytes_vec(families, src, prim)?;
    let start_i = expect_int(&start_v, prim)?;
    let end_i = expect_int(&end_v, prim)?;
    let (Some(start), Some(end)) = (int_to_usize(start_i), int_to_usize(end_i)) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    if start > end || end > src_bytes.len() {
        return Ok(Value::atom(atoms.out_of_bounds));
    }
    out.extend_from_slice(&src_bytes[start..end]);
    Ok(Value::Bytes(out))
}

fn eval_set_at(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::BytesSetAt;
    let [bs, idx_v, byte_v] = take_n::<3>(args, prim)?;
    if bs.is_atom() || idx_v.is_atom() || byte_v.is_atom() {
        return propagate(
            Prim::BytesSetAt,
            &[
                (&bs, is_bytes(families, &bs)),
                (&idx_v, matches!(idx_v, Value::Int(_))),
                (&byte_v, matches!(byte_v, Value::Int(_))),
            ],
            atoms,
        );
    }
    let mut out = extract_bytes_vec(families, bs, prim)?;
    let idx_i = expect_int(&idx_v, prim)?;
    let byte_i = expect_int(&byte_v, prim)?;
    let (Some(idx), Some(byte)) = (int_to_usize(idx_i), int_to_byte(byte_i)) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    let Some(slot) = out.get_mut(idx) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    *slot = byte;
    Ok(Value::Bytes(out))
}

fn eval_shift_range(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::BytesShiftRange;
    let [bs, src_v, dst_v, count_v] = take_n::<4>(args, prim)?;
    if bs.is_atom() || src_v.is_atom() || dst_v.is_atom() || count_v.is_atom() {
        return propagate(
            Prim::BytesShiftRange,
            &[
                (&bs, is_bytes(families, &bs)),
                (&src_v, matches!(src_v, Value::Int(_))),
                (&dst_v, matches!(dst_v, Value::Int(_))),
                (&count_v, matches!(count_v, Value::Int(_))),
            ],
            atoms,
        );
    }
    let mut out = extract_bytes_vec(families, bs, prim)?;
    let (src_i, dst_i, count_i) = (
        expect_int(&src_v, prim)?,
        expect_int(&dst_v, prim)?,
        expect_int(&count_v, prim)?,
    );
    let (Some(src), Some(dst), Some(count)) = (
        int_to_usize(src_i),
        int_to_usize(dst_i),
        int_to_usize(count_i),
    ) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    let len = out.len();
    let Some(src_end) = src.checked_add(count) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    let Some(dst_end) = dst.checked_add(count) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    if src_end > len || dst_end > len {
        return Ok(Value::atom(atoms.out_of_bounds));
    }
    out.copy_within(src..src_end, dst);
    Ok(Value::Bytes(out))
}

fn eval_get_le<const N: usize>(
    families: &FamilyArena,
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let [bs, off_v] = take_n::<2>(args, prim)?;
    if bs.is_atom() || off_v.is_atom() {
        return propagate(
            prim,
            &[
                (&bs, is_bytes(families, &bs)),
                (&off_v, matches!(off_v, Value::Int(_))),
            ],
            atoms,
        );
    }
    let raw = extract_bytes_vec(families, bs, prim)?;
    let off_i = expect_int(&off_v, prim)?;
    let Some(off) = int_to_usize(off_i) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    let Some(slice) = off.checked_add(N).and_then(|end| raw.get(off..end)) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    let val = if N == 4 {
        let mut arr = [0u8; 4];
        arr.copy_from_slice(slice);
        Int::from(u64::from(u32::from_le_bytes(arr)))
    } else {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(slice);
        Int::from(u64::from_le_bytes(arr))
    };
    Ok(Value::Int(val))
}

#[cfg(test)]
#[path = "coll_bytes_mut_tests.rs"]
mod tests;
