//! UMP-8 unique-owner in-place `Bytes` builder and mutation operations
//! (`BytesAppendSlice`, `BytesSetAt`, `BytesShiftRange`, and statically-unique
//! `rc == 1` fast paths audited under `ZED_RT_ASSERT_UNIQUE=1`).

#![forbid(unsafe_code)]

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::BytesSliceBody;
use crate::heap_raw::len_to_u32;
use crate::owned::OwnedWord;
use crate::word::{SMALL_INLINE_CAP, Word};

#[inline]
fn bytes_buf_hdr(len: u32, cap: u32) -> RcHeader {
    RcHeader {
        refcount: std::sync::atomic::AtomicU64::new(1),
        tag: ObjTag::BytesBuf,
        aux: 0,
        flags: 0,
        len,
        cap,
        reserved: 0,
    }
}

#[inline]
fn next_cap(total: usize) -> Result<u32, RtError> {
    let len_u32 = len_to_u32(total)?;
    Ok(total
        .checked_next_power_of_two()
        .and_then(|c| u32::try_from(c).ok())
        .unwrap_or(len_u32))
}

#[inline]
fn check_range(start: usize, end: usize, len: usize) -> Result<usize, RtError> {
    if start > end || end > len {
        return Err(RtError::OutOfBounds {
            index: end.max(start),
            len,
        });
    }
    Ok(end - start)
}

#[inline]
fn check_shift(src: usize, dst: usize, count: usize, len: usize) -> Result<(), RtError> {
    let src_end = src.checked_add(count).ok_or(RtError::OutOfBounds {
        index: usize::MAX,
        len,
    })?;
    let dst_end = dst.checked_add(count).ok_or(RtError::OutOfBounds {
        index: usize::MAX,
        len,
    })?;
    if src_end > len || dst_end > len {
        return Err(RtError::OutOfBounds {
            index: src_end.max(dst_end),
            len,
        });
    }
    Ok(())
}

impl RtHeap {
    fn slice_meta(&self, word: Word) -> Result<(NonNull<RcHeader>, BytesSliceBody), RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::BytesSlice {
            return Err(RtError::TagMismatch {
                expected: ObjTag::BytesSlice,
                actual: hdr.tag,
            });
        }
        Ok((ptr, *self.bytes_slice_body_ref(ptr)))
    }

    fn alloc_buf(&mut self, len: usize, cap: u32) -> Result<NonNull<RcHeader>, RtError> {
        self.alloc_raw(bytes_buf_hdr(len_to_u32(len)?, cap))
    }

    fn wrap_buf(&mut self, buf_ptr: NonNull<RcHeader>, len: usize) -> Result<Word, RtError> {
        let buf = Self::word_from_ptr(buf_ptr);
        self.alloc_bytes_slice_raw(BytesSliceBody {
            buf,
            offset: 0,
            len: len as u64,
        })
        .inspect_err(|_| self.release_live(buf))
    }

    fn unique_append_buf(
        &self,
        body: BytesSliceBody,
        extra_len: usize,
    ) -> Option<(NonNull<RcHeader>, usize)> {
        let buf_ptr = Self::opt_ptr(body.buf)?;
        if !self.is_unique_ptr(buf_ptr) {
            return None;
        }
        let hdr = self.header_ref(buf_ptr);
        if body.offset.checked_add(body.len) != Some(u64::from(hdr.len)) {
            return None;
        }
        let end = hdr.len as usize;
        (end.checked_add(extra_len)? <= hdr.cap as usize).then_some((buf_ptr, end))
    }

    fn shift_buf_in_place(&self, buf_ptr: NonNull<RcHeader>, src: usize, dst: usize, count: usize) {
        let total = self.header_ref(buf_ptr).len as usize;
        let mut tmp = [0u8; 64];
        if dst < src {
            let mut done = 0usize;
            while done < count {
                let n = (count - done).min(tmp.len());
                let raw = self.bytes_slice_raw(buf_ptr, total);
                tmp[..n].copy_from_slice(&raw[src + done..src + done + n]);
                Self::write_bytes_at_offset(buf_ptr, dst + done, &tmp[..n]);
                done += n;
            }
        } else {
            let mut rem = count;
            while rem > 0 {
                let n = rem.min(tmp.len());
                rem -= n;
                let raw = self.bytes_slice_raw(buf_ptr, total);
                tmp[..n].copy_from_slice(&raw[src + rem..src + rem + n]);
                Self::write_bytes_at_offset(buf_ptr, dst + rem, &tmp[..n]);
            }
        }
    }

    fn append_bytes_core(
        &mut self,
        old: Word,
        extra: &[u8],
        assume_unique: bool,
    ) -> Result<Word, RtError> {
        if extra.is_empty() {
            let _ = self.bytes_len_inner(old)?;
            return Ok(old);
        }
        if old.is_small_bytes() {
            let (mut buf, len) = old.unpack_small_bytes();
            let total = len + extra.len();
            if total <= SMALL_INLINE_CAP {
                buf[len..total].copy_from_slice(extra);
                return Ok(Word::small_bytes(&buf[..total]).unwrap_or_else(Word::unit));
            }
            let dst = self.alloc_buf(total, next_cap(total)?)?;
            Self::write_bytes_at_offset(dst, 0, &buf[..len]);
            Self::write_bytes_at_offset(dst, len, extra);
            return self.wrap_buf(dst, total);
        }
        let (ptr, body) = self.slice_meta(old)?;
        let total = (body.len as usize)
            .checked_add(extra.len())
            .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
        if assume_unique || self.is_unique_ptr(ptr) {
            if let Some((buf_ptr, end)) = self.unique_append_buf(body, extra.len()) {
                Self::write_bytes_at_offset(buf_ptr, end, extra);
                self.set_header_len(buf_ptr, (end + extra.len()) as u32);
                self.bytes_slice_body_mut(ptr).len = total as u64;
                self.bump_reuse_count();
                return Ok(old);
            }
            let dst = self.alloc_buf(total, next_cap(total)?)?;
            Self::write_bytes_at_offset(dst, 0, self.bytes_slice_from_ptr(ptr));
            Self::write_bytes_at_offset(dst, body.len as usize, extra);
            let dst_body = self.bytes_slice_body_mut(ptr);
            (dst_body.buf, dst_body.offset, dst_body.len) =
                (Self::word_from_ptr(dst), 0, total as u64);
            self.release_live(body.buf);
            self.bump_reuse_count();
            return Ok(old);
        }
        let dst = self.alloc_buf(total, next_cap(total)?)?;
        Self::write_bytes_at_offset(dst, 0, self.bytes_slice_from_ptr(ptr));
        Self::write_bytes_at_offset(dst, body.len as usize, extra);
        let out = self.wrap_buf(dst, total)?;
        self.release_live(old);
        Ok(out)
    }

    fn append_slice_core(
        &mut self,
        dst: Word,
        src: Word,
        start: usize,
        end: usize,
        assume_unique: bool,
    ) -> Result<Word, RtError> {
        let src_len = self.bytes_len_inner(src)?;
        let copy_len = check_range(start, end, src_len)?;
        if copy_len == 0 {
            let _ = self.bytes_len_inner(dst)?;
            return Ok(dst);
        }
        if !dst.is_small_bytes() {
            let (ptr, body) = self.slice_meta(dst)?;
            let total = (body.len as usize)
                .checked_add(copy_len)
                .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
            if (assume_unique || self.is_unique_ptr(ptr))
                && let Some((buf_ptr, buf_end)) = self.unique_append_buf(body, copy_len)
            {
                let view = self.bytes_as_slice_inner(src)?;
                Self::write_bytes_at_offset(buf_ptr, buf_end, &view[start..end]);
                self.set_header_len(buf_ptr, (buf_end + copy_len) as u32);
                self.bytes_slice_body_mut(ptr).len = total as u64;
                self.bump_reuse_count();
                return Ok(dst);
            }
        }
        let owned_copy: Vec<u8> = self.bytes_as_slice_inner(src)?[start..end].to_vec();
        self.append_bytes_core(dst, &owned_copy, assume_unique)
    }

    fn set_at_core(
        &mut self,
        old: Word,
        idx: usize,
        byte: u8,
        assume_unique: bool,
    ) -> Result<Word, RtError> {
        if old.is_small_bytes() {
            let (mut buf, len) = old.unpack_small_bytes();
            if idx >= len {
                return Err(RtError::OutOfBounds { index: idx, len });
            }
            buf[idx] = byte;
            return Ok(Word::small_bytes(&buf[..len]).unwrap_or_else(Word::unit));
        }
        let (ptr, body) = self.slice_meta(old)?;
        let len = body.len as usize;
        if idx >= len {
            return Err(RtError::OutOfBounds { index: idx, len });
        }
        let slice_unique = assume_unique || self.is_unique_ptr(ptr);
        if slice_unique
            && let Some(buf_ptr) = Self::opt_ptr(body.buf)
            && self.is_unique_ptr(buf_ptr)
        {
            Self::write_bytes_at_offset(buf_ptr, body.offset as usize + idx, &[byte]);
            self.bump_reuse_count();
            return Ok(old);
        }
        let dst = self.alloc_buf(len, next_cap(len)?)?;
        Self::write_bytes_at_offset(dst, 0, self.bytes_slice_from_ptr(ptr));
        Self::write_bytes_at_offset(dst, idx, &[byte]);
        if slice_unique {
            let dst_body = self.bytes_slice_body_mut(ptr);
            (dst_body.buf, dst_body.offset, dst_body.len) =
                (Self::word_from_ptr(dst), 0, len as u64);
            self.release_live(body.buf);
            self.bump_reuse_count();
            return Ok(old);
        }
        let out = self.wrap_buf(dst, len)?;
        self.release_live(old);
        Ok(out)
    }

    fn shift_range_core(
        &mut self,
        old: Word,
        src_off: usize,
        dst_off: usize,
        count: usize,
        assume_unique: bool,
    ) -> Result<Word, RtError> {
        if old.is_small_bytes() {
            let (mut buf, len) = old.unpack_small_bytes();
            check_shift(src_off, dst_off, count, len)?;
            if count > 0 && src_off != dst_off {
                buf.copy_within(src_off..src_off + count, dst_off);
            }
            return Ok(Word::small_bytes(&buf[..len]).unwrap_or_else(Word::unit));
        }
        let (ptr, body) = self.slice_meta(old)?;
        let len = body.len as usize;
        check_shift(src_off, dst_off, count, len)?;
        if count == 0 || src_off == dst_off {
            return Ok(old);
        }
        let slice_unique = assume_unique || self.is_unique_ptr(ptr);
        if slice_unique
            && let Some(buf_ptr) = Self::opt_ptr(body.buf)
            && self.is_unique_ptr(buf_ptr)
        {
            let base = body.offset as usize;
            self.shift_buf_in_place(buf_ptr, base + src_off, base + dst_off, count);
            self.bump_reuse_count();
            return Ok(old);
        }
        let dst = self.alloc_buf(len, next_cap(len)?)?;
        Self::write_bytes_at_offset(dst, 0, self.bytes_slice_from_ptr(ptr));
        self.shift_buf_in_place(dst, src_off, dst_off, count);
        if slice_unique {
            let dst_body = self.bytes_slice_body_mut(ptr);
            (dst_body.buf, dst_body.offset, dst_body.len) =
                (Self::word_from_ptr(dst), 0, len as u64);
            self.release_live(body.buf);
            self.bump_reuse_count();
            return Ok(old);
        }
        let out = self.wrap_buf(dst, len)?;
        self.release_live(old);
        Ok(out)
    }

    /// Appends `src[start..end]` to owned `dst`, reusing unique capacity in place (`0 B` alloc).
    pub(crate) fn bytes_append_slice_inner(
        &mut self,
        dst: Word,
        src: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        self.append_slice_core(dst, src, start, end, false)
    }

    /// Replaces byte `idx` in owned `old` with `byte`, mutating in place when unique (`0 B` alloc).
    pub(crate) fn bytes_set_at_inner(
        &mut self,
        old: Word,
        idx: usize,
        byte: u8,
    ) -> Result<Word, RtError> {
        self.set_at_core(old, idx, byte, false)
    }

    /// Shifts `count` bytes from `src_off` to `dst_off` in owned `old` (overlapping-safe).
    pub(crate) fn bytes_shift_range_inner(
        &mut self,
        old: Word,
        src_off: usize,
        dst_off: usize,
        count: usize,
    ) -> Result<Word, RtError> {
        self.shift_range_core(old, src_off, dst_off, count, false)
    }

    fn audit_unique(&mut self, old: Word) -> Result<(), RtError> {
        if self.assert_unique_poison() {
            let _ = self.assert_unique_inner(old)?;
        }
        Ok(())
    }

    /// Statically-unique (`StaticCard::Unique`) single-byte append (elides CoW branch).
    pub(crate) fn bytes_push_byte_unique_inner(
        &mut self,
        old: Word,
        byte: u8,
    ) -> Result<Word, RtError> {
        self.audit_unique(old)?;
        self.append_bytes_core(old, &[byte], true)
    }

    /// Statically-unique (`StaticCard::Unique`) LE `u32` append (elides CoW branch).
    pub(crate) fn bytes_push_u32_le_unique_inner(
        &mut self,
        old: Word,
        val: u32,
    ) -> Result<Word, RtError> {
        self.audit_unique(old)?;
        self.append_bytes_core(old, &val.to_le_bytes(), true)
    }

    /// Statically-unique (`StaticCard::Unique`) LE `u64` append (elides CoW branch).
    pub(crate) fn bytes_push_u64_le_unique_inner(
        &mut self,
        old: Word,
        val: u64,
    ) -> Result<Word, RtError> {
        self.audit_unique(old)?;
        self.append_bytes_core(old, &val.to_le_bytes(), true)
    }

    /// Statically-unique (`StaticCard::Unique`) sub-slice append (elides CoW branch).
    pub(crate) fn bytes_append_slice_unique_inner(
        &mut self,
        dst: Word,
        src: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        self.audit_unique(dst)?;
        self.append_slice_core(dst, src, start, end, true)
    }

    /// Statically-unique (`StaticCard::Unique`) byte update (elides CoW branch).
    pub(crate) fn bytes_set_at_unique_inner(
        &mut self,
        old: Word,
        idx: usize,
        byte: u8,
    ) -> Result<Word, RtError> {
        self.audit_unique(old)?;
        self.set_at_core(old, idx, byte, true)
    }

    /// Statically-unique (`StaticCard::Unique`) intra-buffer shift (elides CoW branch).
    pub(crate) fn bytes_shift_range_unique_inner(
        &mut self,
        old: Word,
        src_off: usize,
        dst_off: usize,
        count: usize,
    ) -> Result<Word, RtError> {
        self.audit_unique(old)?;
        self.shift_range_core(old, src_off, dst_off, count, true)
    }

    /// Safely appends `src[start..end]` to owned `dst`.
    pub fn bytes_append_slice_owned(
        &mut self,
        dst: OwnedWord,
        src: &OwnedWord,
        start: usize,
        end: usize,
    ) -> Result<OwnedWord, RtError> {
        let (wd, ws) = (self.check_owned(&dst)?, self.check_owned(src)?);
        let out = self.bytes_append_slice_inner(wd, ws, start, end)?;
        Ok(self.wrap_allocated(out))
    }

    /// Safely updates byte `idx` in owned `old`.
    pub fn bytes_set_at_owned(
        &mut self,
        old: OwnedWord,
        idx: usize,
        byte: u8,
    ) -> Result<OwnedWord, RtError> {
        let w = self.check_owned(&old)?;
        let out = self.bytes_set_at_inner(w, idx, byte)?;
        Ok(self.wrap_allocated(out))
    }

    /// Safely shifts `count` bytes from `src_off` to `dst_off` in owned `old`.
    pub fn bytes_shift_range_owned(
        &mut self,
        old: OwnedWord,
        src_off: usize,
        dst_off: usize,
        count: usize,
    ) -> Result<OwnedWord, RtError> {
        let w = self.check_owned(&old)?;
        let out = self.bytes_shift_range_inner(w, src_off, dst_off, count)?;
        Ok(self.wrap_allocated(out))
    }
}

#[cfg(test)]
#[path = "bytes_mut_tests.rs"]
mod tests;
