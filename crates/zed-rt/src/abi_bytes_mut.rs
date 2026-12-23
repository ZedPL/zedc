//! C-ABI entrypoints for UMP-8 unique-owner `Bytes` builder and multi-byte LE
//! primitives (`zed_rt_bytes_*_w`), automatically linked into both JIT and AOT ELFs.

use crate::abi::ctx_mut;
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

#[inline]
#[expect(unsafe_code, reason = "C-ABI Word pair reconstruction")]
fn raw_w(t: u64, p: u64) -> Word {
    // SAFETY: Caller passes raw `(tag, payload)` parts of a valid ABI `Word`.
    unsafe { Word::from_raw_parts(t, p) }
}

#[inline]
const fn oob_atom(atoms: u64) -> Word {
    Word::atom((atoms & 0xFFFF_FFFF) as u32)
}

#[inline]
const fn type_atom(atoms: u64) -> Word {
    Word::atom((atoms >> 32) as u32)
}

#[inline]
fn is_atom_word(heap: &RtHeap, w: Word) -> bool {
    w.as_atom().is_some()
        || (!w.is_scalar()
            && heap
                .header_inner(w)
                .is_ok_and(|h| h.tag == ObjTag::AtomPayload))
}

#[derive(Clone, Copy)]
enum IntWord {
    Val(u64),
    OutOfBounds,
    TypeMismatch,
}

fn decode_u64(heap: &RtHeap, w: Word) -> IntWord {
    if let Some(i) = w.as_int() {
        return u64::try_from(i).map_or(IntWord::OutOfBounds, IntWord::Val);
    }
    if let Ok((sign, limbs)) = heap.bigint_parts_inner(w) {
        return if sign == 0 || limbs.is_empty() {
            IntWord::Val(0)
        } else if sign > 0 && limbs.len() == 1 {
            IntWord::Val(limbs[0])
        } else {
            IntWord::OutOfBounds
        };
    }
    IntWord::TypeMismatch
}

fn decode_usize(heap: &RtHeap, w: Word) -> IntWord {
    match decode_u64(heap, w) {
        IntWord::Val(v) => usize::try_from(v).map_or(IntWord::OutOfBounds, |_| IntWord::Val(v)),
        other => other,
    }
}

fn map_rt_err(err: &RtError, atoms: u64) -> Word {
    match err {
        RtError::OutOfBounds { .. } => oob_atom(atoms),
        RtError::OutOfMemory { .. } => Word::atom(builtin_atom::ALLOC_FAILED),
        _ => type_atom(atoms),
    }
}

fn finish_owned(c: &mut RtContext, owned: Word, res: Result<Word, RtError>, atoms: u64) -> Word {
    match res {
        Ok(out) => out,
        Err(ref err) => {
            c.heap.release_live(owned);
            map_rt_err(err, atoms)
        }
    }
}

fn propagate_owned_slot0(c: &mut RtContext, owned: Word, borrowed: &[Word]) -> Option<Word> {
    if is_atom_word(&c.heap, owned) {
        return Some(owned);
    }
    for &b in borrowed {
        if is_atom_word(&c.heap, b) {
            c.heap.retain_live(b);
            c.heap.release_live(owned);
            return Some(b);
        }
    }
    None
}

fn propagate_borrowed(c: &mut RtContext, args: &[Word]) -> Option<Word> {
    for &a in args {
        if is_atom_word(&c.heap, a) {
            c.heap.retain_live(a);
            return Some(a);
        }
    }
    None
}

crate::zed_abi_fn! {
/// Pre-allocates empty `Bytes` with capacity `cap` (`0 B` heap when `cap <= 14`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesWithCap entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_with_cap_w(
    ctx: *mut RtContext,
    cap_t: u64,
    cap_p: u64,
    atoms: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let cap_w = raw_w(cap_t, cap_p);
    if let Some(atom) = propagate_borrowed(c, &[cap_w]) {
        return atom;
    }
    let cap = match decode_u64(&c.heap, cap_w) {
        IntWord::Val(v) if v <= u64::from(u32::MAX) => v as usize,
        IntWord::Val(_) | IntWord::OutOfBounds => return oob_atom(atoms),
        IntWord::TypeMismatch => return type_atom(atoms),
    };
    match c.heap.bytes_with_cap(cap) {
        Ok(w) => w,
        Err(ref e) => map_rt_err(e, atoms),
    }
}

/// Appends one byte to owned `bytes` (`unique != 0` elides CoW branch).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesPush entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_push_w(
    ctx: *mut RtContext,
    bt: u64,
    bp: u64,
    vt: u64,
    vp: u64,
    atoms: u64,
    unique: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let (bs, val_w) = (raw_w(bt, bp), raw_w(vt, vp));
    if let Some(atom) = propagate_owned_slot0(c, bs, &[val_w]) {
        return atom;
    }
    let byte = match decode_u64(&c.heap, val_w) {
        IntWord::Val(v) if v <= u64::from(u8::MAX) => v as u8,
        IntWord::Val(_) | IntWord::OutOfBounds => {
            c.heap.release_live(bs);
            return oob_atom(atoms);
        }
        IntWord::TypeMismatch => {
            c.heap.release_live(bs);
            return type_atom(atoms);
        }
    };
    let res = if unique != 0 {
        c.heap.bytes_push_byte_unique_inner(bs, byte)
    } else {
        c.heap.bytes_push_byte_inner(bs, byte)
    };
    finish_owned(c, bs, res, atoms)
}

/// Appends little-endian `u32` to owned `bytes` (`unique != 0` elides CoW branch).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesPushU32Le entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_push_u32_le_w(
    ctx: *mut RtContext,
    bt: u64,
    bp: u64,
    vt: u64,
    vp: u64,
    atoms: u64,
    unique: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let (bs, val_w) = (raw_w(bt, bp), raw_w(vt, vp));
    if let Some(atom) = propagate_owned_slot0(c, bs, &[val_w]) {
        return atom;
    }
    let val = match decode_u64(&c.heap, val_w) {
        IntWord::Val(v) if v <= u64::from(u32::MAX) => v as u32,
        IntWord::Val(_) | IntWord::OutOfBounds => {
            c.heap.release_live(bs);
            return oob_atom(atoms);
        }
        IntWord::TypeMismatch => {
            c.heap.release_live(bs);
            return type_atom(atoms);
        }
    };
    let res = if unique != 0 {
        c.heap.bytes_push_u32_le_unique_inner(bs, val)
    } else {
        c.heap.bytes_push_u32_le_inner(bs, val)
    };
    finish_owned(c, bs, res, atoms)
}

/// Appends little-endian `u64` to owned `bytes` (`unique != 0` elides CoW branch).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesPushU64Le entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_push_u64_le_w(
    ctx: *mut RtContext,
    bt: u64,
    bp: u64,
    vt: u64,
    vp: u64,
    atoms: u64,
    unique: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let (bs, val_w) = (raw_w(bt, bp), raw_w(vt, vp));
    if let Some(atom) = propagate_owned_slot0(c, bs, &[val_w]) {
        return atom;
    }
    let val = match decode_u64(&c.heap, val_w) {
        IntWord::Val(v) => v,
        IntWord::OutOfBounds => {
            c.heap.release_live(bs);
            return oob_atom(atoms);
        }
        IntWord::TypeMismatch => {
            c.heap.release_live(bs);
            return type_atom(atoms);
        }
    };
    let res = if unique != 0 {
        c.heap.bytes_push_u64_le_unique_inner(bs, val)
    } else {
        c.heap.bytes_push_u64_le_inner(bs, val)
    };
    finish_owned(c, bs, res, atoms)
}

/// Appends `src[start..end]` to owned `dst` (`unique != 0` elides CoW branch).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesAppendSlice entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_append_slice_w(
    ctx: *mut RtContext,
    dt: u64,
    dp: u64,
    st: u64,
    sp: u64,
    lot: u64,
    lop: u64,
    hit: u64,
    hip: u64,
    atoms: u64,
    unique: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let (dst, src) = (raw_w(dt, dp), raw_w(st, sp));
    let (lo_w, hi_w) = (raw_w(lot, lop), raw_w(hit, hip));
    if let Some(atom) = propagate_owned_slot0(c, dst, &[src, lo_w, hi_w]) {
        return atom;
    }
    let (start, end) = match (decode_usize(&c.heap, lo_w), decode_usize(&c.heap, hi_w)) {
        (IntWord::Val(a), IntWord::Val(b)) => (a as usize, b as usize),
        (IntWord::TypeMismatch, _) | (_, IntWord::TypeMismatch) => {
            c.heap.release_live(dst);
            return type_atom(atoms);
        }
        _ => {
            c.heap.release_live(dst);
            return oob_atom(atoms);
        }
    };
    let res = if unique != 0 {
        c.heap.bytes_append_slice_unique_inner(dst, src, start, end)
    } else {
        c.heap.bytes_append_slice_inner(dst, src, start, end)
    };
    finish_owned(c, dst, res, atoms)
}

/// Replaces byte `idx` in owned `bytes` with `byte` (`unique != 0` elides CoW branch).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesSetAt entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_set_at_w(
    ctx: *mut RtContext,
    bt: u64,
    bp: u64,
    it: u64,
    ip: u64,
    vt: u64,
    vp: u64,
    atoms: u64,
    unique: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let bs = raw_w(bt, bp);
    let (idx_w, val_w) = (raw_w(it, ip), raw_w(vt, vp));
    if let Some(atom) = propagate_owned_slot0(c, bs, &[idx_w, val_w]) {
        return atom;
    }
    let (idx, byte) = match (decode_usize(&c.heap, idx_w), decode_u64(&c.heap, val_w)) {
        (IntWord::Val(i), IntWord::Val(v)) if v <= u64::from(u8::MAX) => (i as usize, v as u8),
        (IntWord::TypeMismatch, _) | (_, IntWord::TypeMismatch) => {
            c.heap.release_live(bs);
            return type_atom(atoms);
        }
        _ => {
            c.heap.release_live(bs);
            return oob_atom(atoms);
        }
    };
    let res = if unique != 0 {
        c.heap.bytes_set_at_unique_inner(bs, idx, byte)
    } else {
        c.heap.bytes_set_at_inner(bs, idx, byte)
    };
    finish_owned(c, bs, res, atoms)
}

/// Shifts `count` bytes from `src_off` to `dst_off` in owned `bytes`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesShiftRange entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_shift_range_w(
    ctx: *mut RtContext,
    bt: u64,
    bp: u64,
    st: u64,
    sp: u64,
    dt: u64,
    dp: u64,
    ct: u64,
    cp: u64,
    atoms: u64,
    unique: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let bs = raw_w(bt, bp);
    let (sw, dw, cw) = (raw_w(st, sp), raw_w(dt, dp), raw_w(ct, cp));
    if let Some(atom) = propagate_owned_slot0(c, bs, &[sw, dw, cw]) {
        return atom;
    }
    let (src_off, dst_off, count) = match (
        decode_usize(&c.heap, sw),
        decode_usize(&c.heap, dw),
        decode_usize(&c.heap, cw),
    ) {
        (IntWord::Val(s), IntWord::Val(d), IntWord::Val(n)) => (s as usize, d as usize, n as usize),
        (IntWord::TypeMismatch, _, _)
        | (_, IntWord::TypeMismatch, _)
        | (_, _, IntWord::TypeMismatch) => {
            c.heap.release_live(bs);
            return type_atom(atoms);
        }
        _ => {
            c.heap.release_live(bs);
            return oob_atom(atoms);
        }
    };
    let res = if unique != 0 {
        c.heap
            .bytes_shift_range_unique_inner(bs, src_off, dst_off, count)
    } else {
        c.heap.bytes_shift_range_inner(bs, src_off, dst_off, count)
    };
    finish_owned(c, bs, res, atoms)
}

/// Reads a little-endian `u32` at `offset` from borrowed `bytes`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesGetU32Le entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_get_u32_le_w(
    ctx: *mut RtContext,
    bt: u64,
    bp: u64,
    ot: u64,
    op: u64,
    atoms: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let (bs, off_w) = (raw_w(bt, bp), raw_w(ot, op));
    if let Some(atom) = propagate_borrowed(c, &[bs, off_w]) {
        return atom;
    }
    let off = match decode_usize(&c.heap, off_w) {
        IntWord::Val(v) => v as usize,
        IntWord::OutOfBounds => return oob_atom(atoms),
        IntWord::TypeMismatch => return type_atom(atoms),
    };
    match c.heap.bytes_get_u32_le_inner(bs, off) {
        Ok(v) => Word::int(i64::from(v)),
        Err(ref e) => map_rt_err(e, atoms),
    }
}

/// Reads a little-endian `u64` at `offset` from borrowed `bytes` (promotes `> i64::MAX` to `BigInt`).
///
/// # Safety
/// `ctx` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI UMP-8 BytesGetU64Le entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_bytes_get_u64_le_w(
    ctx: *mut RtContext,
    bt: u64,
    bp: u64,
    ot: u64,
    op: u64,
    atoms: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx` and live `Word` parts.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return type_atom(atoms);
    };
    let (bs, off_w) = (raw_w(bt, bp), raw_w(ot, op));
    if let Some(atom) = propagate_borrowed(c, &[bs, off_w]) {
        return atom;
    }
    let off = match decode_usize(&c.heap, off_w) {
        IntWord::Val(v) => v as usize,
        IntWord::OutOfBounds => return oob_atom(atoms),
        IntWord::TypeMismatch => return type_atom(atoms),
    };
    match c.heap.bytes_get_u64_le_inner(bs, off) {
        Ok(v) => match i64::try_from(v) {
            Ok(i) => Word::int(i),
            Err(_) => match c.heap.alloc_bigint(1, &[v]) {
                Ok(w) => w,
                Err(ref e) => map_rt_err(e, atoms),
            },
        },
        Err(ref e) => map_rt_err(e, atoms),
    }
}
}

#[cfg(test)]
#[path = "abi_bytes_mut_tests.rs"]
mod tests;
