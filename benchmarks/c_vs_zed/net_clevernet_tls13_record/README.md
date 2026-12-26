# CleverNet ChaCha20-Poly1305 TLS 1.3 Record Framing & Stream Mux Benchmark

High-throughput network framing benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -march=native -lm`) against idiomatic pure Zed (`PortCaps = []`) on a complete TLS 1.3 + QUIC stream multiplexing pipeline.

## Protocol Pipeline

1. **RFC 9000 QUIC Variable-Length Integer (Varint) Codec**: 1-, 2-, 4-, and 8-byte varint encoding and decoding, verified by the RFC 9000 Appendix A.1 4-width test vector (`varint_ok=1/1`).
2. **Multiplexed QUIC Frame Packing & Reassembly**: Packs 2 to 4 frames per record (`STREAM`, `CRYPTO`, `MAX_STREAM_DATA`, `PING`) across 16 concurrent bidirectional streams (`stream_id = 0, 4, ..., 60`), then parses all varint headers on the receiver and verifies contiguous per-stream and crypto byte offsets (`mux_ok`).
3. **RFC 8446 TLS 1.3 Record Framing**: Builds `TLSInnerPlaintext` (payload + inner content type + 0..15 bytes of zero padding), 5-byte `TLSCiphertext` outer header AAD, per-record sequence-number XOR nonces, and periodic `KeyUpdate` epoch rotation every 512 records with sequence-number reset.
4. **RFC 8439 ChaCha20-Poly1305 AEAD**: 20-round 32-bit ChaCha20 stream cipher and portable 5x26-bit Poly1305 MAC with constant-time conditional reduction mod `2^130 - 5`, verified by the RFC 8439 Section 2.8.2 test vector (`rfc_ok=1/1`) plus periodic 1-bit AAD/ciphertext tamper rejection checks every 64 records (`tamper_rej`).

## Workload Scales & Expected Checksums

| Scale | CLI Argument | Records | Epochs | Streams | Frames | Varints | Plain Bytes | Wire Bytes | Tamper Checks | Expected Checksum |
|------:|--------------|--------:|-------:|--------:|-------:|--------:|------------:|-----------:|--------------:|-------------------|
| `1x`  | `1` (default)| 2,048   | 4      | 16      | 6,133  | 20,521  | 228,668     | 288,957    | 32/32         | `9c296931b57268bf` |
| `4x`  | `4`          | 8,192   | 16     | 16      | 24,484 | 82,543  | 951,154     | 1,192,703  | 128/128       | `6124e482f1aa9939` |

### Exact Expected Output Lines

`1x`:
```text
net_clevernet_tls13_record scale=1 records=2048 epochs=4 streams=16 frames=6133 varints=20521 plain_bytes=228668 wire_bytes=288957 rfc_ok=1/1 varint_ok=1/1 tag_ok=2048/2048 plain_ok=2048/2048 mux_ok=2048/2048 tamper_rej=32/32 checksum=9c296931b57268bf
```

`4x`:
```text
net_clevernet_tls13_record scale=4 records=8192 epochs=16 streams=16 frames=24484 varints=82543 plain_bytes=951154 wire_bytes=1192703 rfc_ok=1/1 varint_ok=1/1 tag_ok=8192/8192 plain_ok=8192/8192 mux_ok=8192/8192 tamper_rej=128/128 checksum=6124e482f1aa9939
```

## Build & Verification

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
  benchmarks/c_vs_zed/net_clevernet_tls13_record/net_clevernet_tls13_record.c \
  -o /tmp/net_clevernet_tls13_record_c -lm

# Pure Zed
zedc fmt --check benchmarks/c_vs_zed/net_clevernet_tls13_record/net_clevernet_tls13_record.zed
zedc check benchmarks/c_vs_zed/net_clevernet_tls13_record/net_clevernet_tls13_record.zed
zedc emit-obj benchmarks/c_vs_zed/net_clevernet_tls13_record/net_clevernet_tls13_record.zed /tmp/net_clevernet_tls13_record.o
gcc -O2 /tmp/net_clevernet_tls13_record.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/net_clevernet_tls13_record_zed

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/net_clevernet_tls13_record_c 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/net_clevernet_tls13_record_zed 1)
diff -u <(/tmp/net_clevernet_tls13_record_c 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/net_clevernet_tls13_record_zed 4)
```
