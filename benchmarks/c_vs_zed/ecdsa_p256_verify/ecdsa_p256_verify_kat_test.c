/*
 * Unit test for the RFC 6979 A.2.5 KAT self-test success and failure paths
 * in ecdsa_p256_verify.c (kept strictly outside benchmark timing measurements).
 */

#define ECDSA_P256_VERIFY_NO_MAIN
#include "ecdsa_p256_verify.c"

int main(void) {
    AffPt g_aff = {GX_MONT, GY_MONT};
    JacPt g_pt = jac_from_aff(g_aff);
    JacPt gtab[16];
    gtab[0] = jac_inf();
    gtab[1] = g_pt;
    for (int i = 2; i < 16; i++) gtab[i] = jac_add(gtab[i - 1], g_pt);

    U256 zero = {{0ULL, 0ULL, 0ULL, 0ULL}};
    U256 d_kat = u256_from_hex("c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721");
    U256 qx_kat = u256_from_hex("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6");
    U256 qy_kat = u256_from_hex("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
    U256 z_kat = u256_from_hex("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf");
    U256 k_kat = u256_from_hex("a6e3c57dd01abe90086538398355dd4c3b17aa873382b0f24d6129493d8aad60");
    U256 r_kat = u256_from_hex("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716");
    U256 s_kat = u256_from_hex("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");

    /* 1. Valid RFC 6979 A.2.5 vector must pass. */
    if (!run_kat_self_test(d_kat, qx_kat, qy_kat, z_kat, k_kat, r_kat, s_kat, gtab, g_pt)) {
        fprintf(stderr, "FAIL: valid RFC 6979 KAT unexpectedly failed\n");
        return 1;
    }

    /* 2. Failed point-at-infinity prerequisite (d = 0 -> jac_to_aff fails before ecdsa_sign). */
    if (run_kat_self_test(zero, qx_kat, qy_kat, z_kat, k_kat, r_kat, s_kat, gtab, g_pt)) {
        fprintf(stderr, "FAIL: zero private key prerequisite did not fail\n");
        return 1;
    }

    /* 3. Failed public-key x mismatch short-circuits before ecdsa_sign sets r_got/s_got. */
    U256 bad_qx = qx_kat;
    bad_qx.v[0] ^= 1ULL;
    if (run_kat_self_test(d_kat, bad_qx, qy_kat, z_kat, k_kat, r_kat, s_kat, gtab, g_pt)) {
        fprintf(stderr, "FAIL: mismatched qx_kat did not fail\n");
        return 1;
    }

    /* 4. Failed public-key y mismatch short-circuits before ecdsa_sign sets r_got/s_got. */
    U256 bad_qy = qy_kat;
    bad_qy.v[0] ^= 1ULL;
    if (run_kat_self_test(d_kat, qx_kat, bad_qy, z_kat, k_kat, r_kat, s_kat, gtab, g_pt)) {
        fprintf(stderr, "FAIL: mismatched qy_kat did not fail\n");
        return 1;
    }

    /* 5. Failed ecdsa_sign (k = 0 -> R = inf) returns immediately before consuming r_got/s_got. */
    if (run_kat_self_test(d_kat, qx_kat, qy_kat, z_kat, zero, r_kat, s_kat, gtab, g_pt)) {
        fprintf(stderr, "FAIL: zero nonce signing failure did not fail\n");
        return 1;
    }

    /* 6. Mismatched expected r fails immediately. */
    U256 bad_r = r_kat;
    bad_r.v[0] ^= 1ULL;
    if (run_kat_self_test(d_kat, qx_kat, qy_kat, z_kat, k_kat, bad_r, s_kat, gtab, g_pt)) {
        fprintf(stderr, "FAIL: mismatched r_kat did not fail\n");
        return 1;
    }

    /* 7. Mismatched expected s fails immediately. */
    U256 bad_s = s_kat;
    bad_s.v[0] ^= 1ULL;
    if (run_kat_self_test(d_kat, qx_kat, qy_kat, z_kat, k_kat, r_kat, bad_s, gtab, g_pt)) {
        fprintf(stderr, "FAIL: mismatched s_kat did not fail\n");
        return 1;
    }

    printf("ecdsa_p256_verify_kat_test: PASS (7/7 cases)\n");
    return 0;
}
