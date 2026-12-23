//! Deterministic Xoshiro256++ PRNG (seeded via SplitMix64) and backtracking-resistant
//! ChaCha20 DRBG built on [`crate::tls_tcp::chacha20_block`] and [`crate::codec_archive::sha256`].

#![forbid(unsafe_code)]

use crate::codec_archive::sha256;
use crate::tls_tcp::{chacha20_block, wipe_bytes};

/// Deterministic SplitMix64 expander used to initialize [`Xoshiro256PlusPlus`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    pub(crate) const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub(crate) fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Deterministic, non-cryptographic Xoshiro256++ PRNG (Blackman & Vigna).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Xoshiro256PlusPlus {
    s: [u64; 4],
}

impl Xoshiro256PlusPlus {
    /// Seeds Xoshiro256++ deterministically from a single `u64` via SplitMix64.
    #[must_use]
    pub(crate) fn from_seed(seed: u64) -> Self {
        let mut sm = SplitMix64::new(seed);
        let state = [sm.next_u64(), sm.next_u64(), sm.next_u64(), sm.next_u64()];
        Self::from_seed256(state)
    }

    /// Seeds Xoshiro256++ from 256 bits (`[u64; 4]`), normalizing all-zero state via SplitMix64.
    #[must_use]
    pub(crate) fn from_seed256(seed: [u64; 4]) -> Self {
        if seed == [0, 0, 0, 0] {
            let mut sm = SplitMix64::new(0x243f_6a88_85a3_08d3);
            return Self {
                s: [sm.next_u64(), sm.next_u64(), sm.next_u64(), sm.next_u64()],
            };
        }
        Self { s: seed }
    }

    /// Generates the next 64-bit pseudorandom word.
    #[inline]
    pub(crate) fn next_u64(&mut self) -> u64 {
        let res = self.s[0]
            .wrapping_add(self.s[3])
            .rotate_left(23)
            .wrapping_add(self.s[0]);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        res
    }

    /// Fills `buf` deterministically with little-endian bytes from [`Self::next_u64`].
    pub(crate) fn fill_bytes(&mut self, buf: &mut [u8]) {
        for chunk in buf.chunks_mut(8) {
            let bytes = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&bytes[..chunk.len()]);
        }
    }

    /// Advances the state by `2^128` steps using Blackman & Vigna's jump polynomial.
    pub(crate) fn jump(&mut self) {
        const JUMP: [u64; 4] = [
            0x180e_c6d3_3cfd_0aba,
            0xd5a6_1266_f0c9_392c,
            0xa958_2618_e03f_c9aa,
            0x39ab_dc45_29b1_661c,
        ];
        let mut s0 = 0u64;
        let mut s1 = 0u64;
        let mut s2 = 0u64;
        let mut s3 = 0u64;
        for &word in &JUMP {
            for bit in 0..64 {
                if (word & (1u64 << bit)) != 0 {
                    s0 ^= self.s[0];
                    s1 ^= self.s[1];
                    s2 ^= self.s[2];
                    s3 ^= self.s[3];
                }
                let _ = self.next_u64();
            }
        }
        self.s = [s0, s1, s2, s3];
    }

    /// Deterministically splits an independent child PRNG stream and jumps the parent
    /// forward by `2^128` steps so parent and sibling streams never overlap.
    #[must_use]
    pub(crate) fn split(&mut self) -> Self {
        let mut mix_seed = self.next_u64() ^ 0xa076_1d64_78bd_642f;
        let mut child_state = [0u64; 4];
        for (i, slot) in child_state.iter_mut().enumerate() {
            let mut sm = SplitMix64::new(self.s[i] ^ mix_seed);
            *slot = sm.next_u64();
            mix_seed = sm.next_u64();
        }
        self.jump();
        Self::from_seed256(child_state)
    }
}

/// Backtracking-resistant ChaCha20 cryptographic DRBG with automatic key wiping on drop.
#[derive(Debug)]
pub(crate) struct ChaCha20Drbg {
    key: [u8; 32],
    nonce: [u8; 12],
    counter: u32,
}

impl Drop for ChaCha20Drbg {
    fn drop(&mut self) {
        wipe_bytes(&mut self.key);
        wipe_bytes(&mut self.nonce);
        self.counter = 0;
    }
}

impl ChaCha20Drbg {
    /// Initializes the DRBG from a 256-bit cryptographic seed with domain separation.
    #[must_use]
    pub(crate) fn from_seed(seed: &[u8; 32]) -> Self {
        let mut key_in = [0u8; 48];
        key_in[..16].copy_from_slice(b"zed-csprng-k-v1!");
        key_in[16..].copy_from_slice(seed);
        let key = sha256(&key_in);
        wipe_bytes(&mut key_in);

        let mut nonce_in = [0u8; 48];
        nonce_in[..16].copy_from_slice(b"zed-csprng-n-v1!");
        nonce_in[16..].copy_from_slice(seed);
        let nonce_hash = sha256(&nonce_in);
        let mut nonce = [0u8; 12];
        nonce.copy_from_slice(&nonce_hash[..12]);
        wipe_bytes(&mut nonce_in);

        Self {
            key,
            nonce,
            counter: 0,
        }
    }

    /// Mixes a fresh 256-bit entropy seed into the current key/nonce state (forward + backward secure).
    pub(crate) fn reseed(&mut self, fresh_seed: &[u8; 32]) {
        let mut mix = [0u8; 92];
        mix[..16].copy_from_slice(b"zed-csprng-r-v1!");
        mix[16..48].copy_from_slice(&self.key);
        mix[48..60].copy_from_slice(&self.nonce);
        mix[60..92].copy_from_slice(fresh_seed);
        let new_key = sha256(&mix);
        mix[..16].copy_from_slice(b"zed-csprng-rn-1!");
        let new_nonce_hash = sha256(&mix);
        wipe_bytes(&mut mix);

        self.key = new_key;
        self.nonce.copy_from_slice(&new_nonce_hash[..12]);
        self.counter = 0;
    }

    /// Generates cryptographically strong bytes into `out` and immediately rekeys
    /// for backtracking resistance.
    pub(crate) fn fill_bytes(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(64) {
            if self.counter == u32::MAX {
                self.rekey_fast();
            }
            let mut block = chacha20_block(&self.key, self.counter, &self.nonce);
            self.counter = self.counter.wrapping_add(1);
            chunk.copy_from_slice(&block[..chunk.len()]);
            wipe_bytes(&mut block);
        }
        self.rekey_fast();
    }

    fn rekey_fast(&mut self) {
        let mut blk = chacha20_block(&self.key, self.counter, &self.nonce);
        self.key.copy_from_slice(&blk[..32]);
        self.nonce.copy_from_slice(&blk[32..44]);
        self.counter = 0;
        wipe_bytes(&mut blk);
    }
}
