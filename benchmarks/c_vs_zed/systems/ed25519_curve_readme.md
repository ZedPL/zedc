# `ed25519_curve` — RFC 7748 X25519 Constant-Time Montgomery Ladder (5×51-bit Limbs)

## Algorithm Description

Implements RFC 7748 X25519 Diffie–Hellman scalar multiplication over the Montgomery curve
$v^2 = u^3 + 486662 u^2 + u$ on $\mathrm{GF}(p)$ with $p = 2^{255} - 19$:

- **Field representation:** 5 unsigned radix-$2^{51}$ limbs (`f0..f4`, 51 bits per limb) with lazy carry propagation and constant-time canonical reduction modulo $2^{255}-19$ in `fe_to_bytes`.
- **Constant-time Montgomery ladder:** 255-step ladder (`t = 254..0`) using RFC 7748 scalar clamping (`k[0] &= 248`, `k[31] &= 127`, `k[31] |= 64`), `u[31] &= 127` decoding, branchless XOR conditional swap (`fe_cswap`), and `A24 = 121665`.
- **Modular inversion:** Fixed Curve25519 addition chain computing $z^{2^{255}-21} \bmod p$ (254 squarings, 11 multiplications).
- **C99 vs. Pure-Zed field multiplication:**
  - `ed25519_curve.c` uses `__uint128_t` accumulators for 5×51-bit schoolbook multiplication (`fe_mul`), symmetric squaring (`fe_sq`), and `fe_mul_a24`.
  - `ed25519_curve.zed` (`PortCaps = []`, 471 LOC, max 110 cols, max 59 LOC/fn) uses a 26/25-bit limb split (`lo = f & (2^26 - 1)`, `hi = f >> 26`) so every intermediate product and carry stays strictly below $2^{60} < 2^{63}-1$ (pure unboxed 64-bit integer arithmetic with zero BigInt promotions and zero RC leaks).
- **Deterministic verification:**
  1. Verifies three RFC 7748 Section 5.2 test vectors (`rfc7748_tv1`, `rfc7748_tv2`, and basepoint `X25519(9, 9)`).
  2. Executes `8 * scale` chained RFC 7748 iterated scalar multiplications starting from `k = u = 9` (`out = X25519(k, u); u = k; k = out`), accumulating a running 64-bit FNV-1a checksum (`fnv1a64`) over all 32-byte outputs.

## Input Parameters & Scaling

| Scale | CLI Arg | Chained Scalar Muls | Total X25519 Calls (incl. 3 TVs) | Complexity |
| :--- | :--- | ---: | ---: | :--- |
| `1x` (default) | `1` | 8 | 11 | $O(N)$ |
| `8x` | `8` | 64 | 67 | $O(N)$ |
| RFC 7748 1k check | `125` | 1,000 | 1,003 | $O(N)$ |

## Build & Verification Commands

```bash
# C99 reference
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/systems/ed25519_curve.c -o /tmp/ed25519_curve_c

# Pure-Zed native object + rt_shim + main shim
zedc emit-obj benchmarks/c_vs_zed/systems/ed25519_curve.zed /tmp/ed25519_curve_zed.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c /tmp/s1_main_shim.c -o /tmp/s1_main_shim.o
gcc -O2 -no-pie /tmp/s1_main_shim.o /tmp/rt_shim.o /tmp/ed25519_curve_zed.o -o /tmp/ed25519_curve_zed -lm

# Bit-exact parity & strict zero-leak verification
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/ed25519_curve_zed 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/ed25519_curve_zed 8
```

## Checksum & SHA-256 Parity Log

Both C99 and Pure-Zed (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, 0 RC leaks, 0 traps, exit 0) produce bit-identical stdout at all scales:

### `1x` (`scale=1`, `iters=8`)

```text
bench=ed25519_curve scale=1 iters=8 rfc7748_tv1=PASS rfc7748_tv2=PASS rfc7748_base=PASS
final_u=9f27d5e444cf921b555070201d50d8b116151eacbcadd42acef486195fecd60f
fnv1a64=9bb057e0d3fe27d9
```

- **C99 stdout SHA-256:** `e7ee35c93906564d1924ae679ed6eb443f98e5a53779169fa88dc6b2584f173f`
- **Pure-Zed stdout SHA-256:** `e7ee35c93906564d1924ae679ed6eb443f98e5a53779169fa88dc6b2584f173f`

### `8x` (`scale=8`, `iters=64`)

```text
bench=ed25519_curve scale=8 iters=64 rfc7748_tv1=PASS rfc7748_tv2=PASS rfc7748_base=PASS
final_u=c6fda3595484df14169269b09dd42835c544cd42bfe6d2e107b791ff95678c39
fnv1a64=b700661dead7df3b
```

- **C99 stdout SHA-256:** `c1a06de9d2290954d9ac015e90c456fde7b6ce51db89e7ba4fb44f8ce02f368a`
- **Pure-Zed stdout SHA-256:** `c1a06de9d2290954d9ac015e90c456fde7b6ce51db89e7ba4fb44f8ce02f368a`

### RFC 7748 Section 5.2 1,000-Iteration Check (`scale=125`, `iters=1000`)

```text
bench=ed25519_curve scale=125 iters=1000 rfc7748_tv1=PASS rfc7748_tv2=PASS rfc7748_base=PASS
final_u=684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51
fnv1a64=a8b6647d2d902fb9
```

- **C99 stdout SHA-256:** `8ef6937f40c7ca841af9859cf405e3f1bd0b35db7d7b38e885169ef735039731`
- **Pure-Zed stdout SHA-256:** `8ef6937f40c7ca841af9859cf405e3f1bd0b35db7d7b38e885169ef735039731`
