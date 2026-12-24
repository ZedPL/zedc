//! Tiny-TCB [`HoistCert`] canonical wire codec and strict side-table verifier.
//!
//! Strictly TCB-isolated: depends ONLY on Layer-0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-zir`) and never on `zed-opt` or `zed-stage`.
//! Enforces unique canonical binary encoding (`encode(decode(bytes)) == bytes`),
//! validates `known_non_zero_trip_loops` and `discharged_fallible_nodes`
//! against `before`, and delegates full `O(V + E)` structural replay, purity,
//! totality/dominance, loop-invariance, and `@cryptosafe` checks to
//! [`verify_hoist_cert`].

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_intern::Interner;
use zed_zir::{NodeId, NodeKind, RegionId, ZirModule};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};

pub use crate::hoist_check::{
    HOIST_CERT_HASH_TAG, HoistAuditReport, HoistCert, HoistCheckError, HoistStepCert,
    HoistStepKind, compute_hoist_cert_digest, verify_hoist_cert,
};

/// Binary wire kind tag for [`HoistCert`] (`ZEDVCERT`, version 1, kind 15).
pub const KIND_HOIST_CERT: u8 = 15;

const STEP_KIND_INIT_ONCE: u8 = 0;
const STEP_KIND_LOOP_INVARIANT: u8 = 1;
const MIN_STEP_BYTES: usize = 7;

/// Combined fail-closed error for decoding and strictly verifying a serialized [`HoistCert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum HoistCertBytesError {
    /// Binary wire decoding failed (bad magic, version, kind, truncation, or non-canonical varint).
    #[error("hoist certificate decode failed: {0}")]
    Decode(#[from] CertError),
    /// Independent ZIR verification failed (hash/digest mismatch, forged side-table, or unsafe hoist).
    #[error("hoist certificate verification failed: {0}")]
    Verify(#[from] HoistCheckError),
}

/// Encodes `cert` into its unique canonical binary representation.
#[must_use]
pub fn encode_hoist_cert(cert: &HoistCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_HOIST_CERT);
    w.digest(&cert.before_hash);
    w.digest(&cert.after_hash);
    w.count(cert.steps.len());
    for step in &cert.steps {
        encode_hoist_step(&mut w, step);
    }
    encode_node_list(&mut w, &cert.known_non_zero_trip_loops);
    encode_node_list(&mut w, &cert.discharged_fallible_nodes);
    w.digest(&cert.cert_digest);
    w.into_bytes()
}

fn encode_hoist_step(w: &mut Writer, step: &HoistStepCert) {
    w.u32v(step.node.0);
    w.u32v(step.from_region.0);
    w.u32v(step.to_region.0);
    w.uvarint(u64::from(step.from_depth));
    w.uvarint(u64::from(step.to_depth));
    match step.kind {
        HoistStepKind::InitOnce => w.tag(STEP_KIND_INIT_ONCE),
        HoistStepKind::LoopInvariant {
            target_depth,
            lazy_guarded,
        } => {
            w.tag(STEP_KIND_LOOP_INVARIANT);
            w.uvarint(u64::from(target_depth));
            w.tag(u8::from(lazy_guarded));
        }
    }
    w.uvarint(step.remapped_inputs as u64);
}

fn encode_node_list(w: &mut Writer, nodes: &[NodeId]) {
    w.count(nodes.len());
    for &nid in nodes {
        w.u32v(nid.0);
    }
}

/// Decodes a [`HoistCert`] from its unique canonical binary representation.
///
/// # Errors
/// Fails closed with [`CertError`] on bad magic, unsupported version, wrong
/// kind tag, truncated payload, non-canonical varint/bool, unknown step tag,
/// or trailing bytes.
pub fn decode_hoist_cert(bytes: &[u8]) -> Result<HoistCert, CertError> {
    let mut r = Reader::new(bytes);
    let magic = r.take(CERT_MAGIC.len())?;
    if magic != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver_bytes = r.take(2)?;
    let version = u16::from_le_bytes([ver_bytes[0], ver_bytes[1]]);
    if version != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found: version });
    }
    let kind = r.byte()?;
    if kind != KIND_HOIST_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_HOIST_CERT,
            found: kind,
        });
    }
    let before_hash = r.digest()?;
    let after_hash = r.digest()?;
    let step_count = r.count_min(MIN_STEP_BYTES)?;
    let mut steps = Vec::with_capacity(step_count);
    for _ in 0..step_count {
        steps.push(decode_hoist_step(&mut r)?);
    }
    let known_non_zero_trip_loops = decode_node_list(&mut r)?;
    let discharged_fallible_nodes = decode_node_list(&mut r)?;
    let cert_digest = r.digest()?;
    r.finish()?;
    Ok(HoistCert {
        before_hash,
        after_hash,
        steps,
        known_non_zero_trip_loops,
        discharged_fallible_nodes,
        cert_digest,
    })
}

fn decode_hoist_step(r: &mut Reader<'_>) -> Result<HoistStepCert, CertError> {
    let node = NodeId(r.u32v()?);
    let from_region = RegionId(r.u32v()?);
    let to_region = RegionId(r.u32v()?);
    let from_depth = decode_u16v(r)?;
    let to_depth = decode_u16v(r)?;
    let kind_offset = r.offset();
    let kind = match r.byte()? {
        STEP_KIND_INIT_ONCE => HoistStepKind::InitOnce,
        STEP_KIND_LOOP_INVARIANT => {
            let target_depth = decode_u16v(r)?;
            let lazy_guarded = decode_bool(r)?;
            HoistStepKind::LoopInvariant {
                target_depth,
                lazy_guarded,
            }
        }
        tag => {
            return Err(CertError::InvalidTag {
                offset: kind_offset,
                tag,
            });
        }
    };
    let remapped_inputs = r.u32v()? as usize;
    Ok(HoistStepCert {
        node,
        from_region,
        to_region,
        from_depth,
        to_depth,
        kind,
        remapped_inputs,
    })
}

fn decode_u16v(r: &mut Reader<'_>) -> Result<u16, CertError> {
    let offset = r.offset();
    u16::try_from(r.uvarint()?).map_err(|_| CertError::VarintOutOfRange { offset })
}

fn decode_bool(r: &mut Reader<'_>) -> Result<bool, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}

fn decode_node_list(r: &mut Reader<'_>) -> Result<Vec<NodeId>, CertError> {
    let count = r.count()?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(NodeId(r.u32v()?));
    }
    Ok(out)
}

/// Independently verifies `cert` against `(before, after)` with strict
/// side-table validation before delegating to [`verify_hoist_cert`].
///
/// Rejects forged `known_non_zero_trip_loops` entries that are out-of-bounds or
/// not `NodeKind::Theta`, and rejects forged `discharged_fallible_nodes`
/// entries that are out-of-bounds or not `Const`/`Prim`.
///
/// # Errors
/// Fails closed with [`HoistCheckError`] on any side-table forgery, hash or
/// digest mismatch, or unsafe hoist step.
pub fn verify_hoist_cert_strict(
    before: &ZirModule,
    after: &ZirModule,
    cert: &HoistCert,
    interner: &Interner,
) -> Result<HoistAuditReport, HoistCheckError> {
    for &loop_nid in &cert.known_non_zero_trip_loops {
        let Some(node) = before.nodes.get(loop_nid) else {
            return Err(HoistCheckError::NodeOutOfBounds(loop_nid));
        };
        if !matches!(node.kind, NodeKind::Theta { .. }) {
            return Err(HoistCheckError::UnsupportedNodeKind(loop_nid));
        }
    }
    for &dis_nid in &cert.discharged_fallible_nodes {
        let Some(node) = before.nodes.get(dis_nid) else {
            return Err(HoistCheckError::NodeOutOfBounds(dis_nid));
        };
        if !matches!(node.kind, NodeKind::Const(_) | NodeKind::Prim(_)) {
            return Err(HoistCheckError::UnsupportedNodeKind(dis_nid));
        }
    }
    verify_hoist_cert(before, after, cert, interner)
}

/// Decodes a canonical binary [`HoistCert`] payload and strictly verifies it
/// against `(before, after)`.
///
/// # Errors
/// Returns [`HoistCertBytesError::Decode`] on malformed wire bytes or
/// [`HoistCertBytesError::Verify`] on any verification failure.
pub fn verify_hoist_cert_bytes(
    before: &ZirModule,
    after: &ZirModule,
    bytes: &[u8],
    interner: &Interner,
) -> Result<HoistAuditReport, HoistCertBytesError> {
    let cert = decode_hoist_cert(bytes)?;
    Ok(verify_hoist_cert_strict(before, after, &cert, interner)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_hash::Digest;
    use zed_zir::RegionId;

    fn sample_cert(kind: HoistStepKind) -> HoistCert {
        let bh = Digest::from_bytes([0x11; 32]);
        let ah = Digest::from_bytes([0x22; 32]);
        let step = HoistStepCert {
            node: NodeId(3),
            from_region: RegionId(1),
            to_region: RegionId(0),
            from_depth: 1,
            to_depth: 0,
            kind,
            remapped_inputs: 2,
        };
        let nz = vec![NodeId(5)];
        let ds = vec![NodeId(3)];
        let cert_digest = compute_hoist_cert_digest(bh, ah, &[step], &nz, &ds);
        HoistCert {
            before_hash: bh,
            after_hash: ah,
            steps: vec![step],
            known_non_zero_trip_loops: nz,
            discharged_fallible_nodes: ds,
            cert_digest,
        }
    }

    #[test]
    fn canonical_codec_roundtrips_and_rejects_malformed_bytes() {
        let li = HoistStepKind::LoopInvariant {
            target_depth: 0,
            lazy_guarded: true,
        };
        for kind in [HoistStepKind::InitOnce, li] {
            let cert = sample_cert(kind);
            let wire = encode_hoist_cert(&cert);
            assert_eq!(wire[10], KIND_HOIST_CERT);
            assert_eq!(decode_hoist_cert(&wire), Ok(cert));
        }

        let wire = encode_hoist_cert(&sample_cert(li));
        let mut b = wire.clone();
        b[0] ^= 0xff;
        assert_eq!(decode_hoist_cert(&b), Err(CertError::BadMagic));

        b = wire.clone();
        b[8] = 99;
        assert!(matches!(
            decode_hoist_cert(&b),
            Err(CertError::UnsupportedVersion { found: 99 })
        ));

        b = wire.clone();
        b[10] = 14;
        assert_eq!(
            decode_hoist_cert(&b),
            Err(CertError::WrongKind {
                expected: KIND_HOIST_CERT,
                found: 14,
            })
        );

        for cut in 0..wire.len() {
            assert!(decode_hoist_cert(&wire[..cut]).is_err());
        }

        b = wire.clone();
        b.push(0);
        assert!(matches!(
            decode_hoist_cert(&b),
            Err(CertError::TrailingBytes { .. })
        ));

        // Step starts at 8 + 2 + 1 + 32 + 32 + 1 = 76.
        // Fields: node(76), from_r(77), to_r(78), from_d(79), to_d(80), tag(81), td(82), lazy(83).
        b = wire.clone();
        b[81] = 7;
        assert!(matches!(
            decode_hoist_cert(&b),
            Err(CertError::InvalidTag { tag: 7, .. })
        ));
        b = wire.clone();
        b[83] = 2;
        assert!(matches!(
            decode_hoist_cert(&b),
            Err(CertError::InvalidTag { tag: 2, .. })
        ));

        let mut bd = wire[..79].to_vec();
        bd.extend_from_slice(&[0x80, 0x80, 0x04]); // 65536 > u16::MAX
        bd.extend_from_slice(&wire[80..]);
        assert!(matches!(
            decode_hoist_cert(&bd),
            Err(CertError::VarintOutOfRange { .. })
        ));

        let li_false = HoistStepKind::LoopInvariant {
            target_depth: 1,
            lazy_guarded: false,
        };
        let wf = encode_hoist_cert(&sample_cert(li_false));
        assert_eq!(decode_hoist_cert(&wf), Ok(sample_cert(li_false)));
        let mut bad_rem = wf[..84].to_vec();
        bad_rem.extend_from_slice(&[0xff; 10]);
        assert!(decode_hoist_cert(&bad_rem).is_err());

        let mut interner = Interner::new();
        let mut mb = zed_zir::ModuleBuilder::new();
        let sp = zed_span::Span::synthetic();
        let fi = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int);
        let (fid, r_fn, _) = mb
            .begin_function(interner.intern("f"), &[], true, sp)
            .expect("test");
        mb.set_entry(fid);
        let (c_nid, c_val) = mb
            .emit_const(r_fn, zed_zir::ConstVal::Int(zed_num::Int::from(1)), fi, sp)
            .expect("test");
        let ret_nid = mb.emit_return(r_fn, &[c_val], sp).expect("test");
        mb.set_region_results(r_fn, &[c_val]).expect("test");
        let m = mb.finish();
        let h = zed_zir::alpha_hash_module(&m, &interner).expect("test");
        let empty = HoistCert {
            before_hash: h,
            after_hash: h,
            steps: vec![],
            known_non_zero_trip_loops: vec![],
            discharged_fallible_nodes: vec![c_nid],
            cert_digest: compute_hoist_cert_digest(h, h, &[], &[], &[c_nid]),
        };
        let bytes = encode_hoist_cert(&empty);
        assert!(verify_hoist_cert_bytes(&m, &m, &bytes, &interner).is_ok());
        assert!(matches!(
            verify_hoist_cert_bytes(&m, &m, &b[..2], &interner),
            Err(HoistCertBytesError::Decode(_))
        ));
        let mut bad = empty.clone();
        bad.known_non_zero_trip_loops = vec![NodeId(999)];
        assert_eq!(
            verify_hoist_cert_strict(&m, &m, &bad, &interner),
            Err(HoistCheckError::NodeOutOfBounds(NodeId(999)))
        );
        bad.known_non_zero_trip_loops = vec![c_nid];
        assert_eq!(
            verify_hoist_cert_strict(&m, &m, &bad, &interner),
            Err(HoistCheckError::UnsupportedNodeKind(c_nid))
        );
        bad.known_non_zero_trip_loops.clear();
        bad.discharged_fallible_nodes = vec![NodeId(999)];
        assert_eq!(
            verify_hoist_cert_strict(&m, &m, &bad, &interner),
            Err(HoistCheckError::NodeOutOfBounds(NodeId(999)))
        );
        bad.discharged_fallible_nodes = vec![ret_nid];
        assert_eq!(
            verify_hoist_cert_strict(&m, &m, &bad, &interner),
            Err(HoistCheckError::UnsupportedNodeKind(ret_nid))
        );

        // Cover Display impl of HoistCertBytesError.
        let e1 = HoistCertBytesError::from(CertError::BadMagic);
        let e2 = HoistCertBytesError::from(HoistCheckError::CertDigestMismatch);
        assert!(!e1.to_string().is_empty() && !e2.to_string().is_empty());
    }
}
