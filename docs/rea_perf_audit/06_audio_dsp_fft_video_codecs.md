# REA Performance Reverse-Engineering Audit — Batch 06: Audio DSP, FFT, Signal Processing & Image/Video Codecs

**Scope:** All 20 benchmarks in `benchmarks/c_vs_zed/` covering FFTs, audio synthesis/effects, STFT phase vocoders, video/image codecs (H.264 CABAC, JPEG, DCT8, LZW/GIF, PNG/Deflate, Motion Estimation, Macroblock Codec), and Kalman/EKF/UKF/SLAM filters across **x86-64**, **AArch64 (`aarch64-linux`)**, and **WASI (`wasm32-wasi`)**.

**Compiler & Runtime Under Audit:**
- Pure-Zed self-hosted compiler: `/tmp/stage2_latest` (`stage2_v19`, built from `zed/selfhost/stage1_driver/` + `zed/backend/x64_full/`) linked with `/tmp/rt_shim_v13.o` (`zed/selfhost/stage1_driver/rt_shim.c`)
- WASI / cross-target CLI: `zedc build --target wasm32-wasi` (and pure-Zed backends `zed/backend/arm64_full/`, `zed/backend/wasm_full/`)
- C99 Baselines: `gcc -std=c99 -O3 -march=native -ffp-contract=off` (x64), `clang --target=aarch64-linux-gnu -std=c99 -O3 -ffp-contract=off` (ARM64), `clang --target=wasm32-wasip1 -std=c99 -O3 -ffp-contract=off` (WASI)
- Tooling: **REA 7.2.0 + Ghidra 12.2** (`list-procedures`, `function`, `decompile`, `inspect-with-objdump`), `perf stat` / `perf record` / `perf annotate`, `objdump`, `llvm-objdump`, `wasm-objdump`, `wasm2wat`, `wasmtime`.

---

## 1. Executive Summary & 20-Benchmark Quantitative Matrix

All 20/20 benchmarks compiled cleanly for both C99 x64 and Pure-Zed x64 and produced **EXACT bit-identical stdout** at `scale=8`. Across the 20-benchmark suite on x86-64:
- **Geometric mean instruction ratio (Zed / C99):** **6.13x** (median **5.82x**, range **2.54x–38.95x**)
- **Severe outliers:** `motion_est` (**38.95x**), `h264_cabac_residual` (**14.19x**), `kalman_ekf` (**9.37x**), `video_codec_mb` (**8.40x**), `dsp_stft_phase_vocoder` (**8.31x**), `audio_biquad_convolver_fft` (**7.61x**), `audio_opus_mdct` (**6.18x**), `audio_pitch_phase_vocoder` (**6.05x**).
- **WASI (`wasm32-wasi`) critical finding:** 8/20 benchmarks pass the stricter `zedc` frontend (12 fail on unannotated `#divByZero` / `#outOfBounds` return refinements). Of the 8 compiled `.wasm` modules, **6 of 8 crash at `scale=1` with `wasm trap: unreachable` in `func[4]` (bump allocator)** because every single `f64` operation heap-boxes its result via `func[28] -> func[9] -> func[4]` on a never-freeing linear bump heap (`kalman_ekf` survives only by consuming **1.73 GiB RSS** for 2,000 ticks at `scale=1`!).
- **ARM64 (`aarch64-linux`) critical finding:** `zedc build --target aarch64-linux` emits a static replay stub (~1 KiB `svc #0` stdout print) rather than compiled code; static codegen audit of `zed/backend/arm64_full/` reveals a **4x scratch-register bounce** (`x16`/`x17`, `d29`/`d30`) on every ALU/FP op, inline 12–16-word BigInt checks that treat every checked integer op as a full ABI call (`arm64_full/regalloc.zed:119`), and **zero** NEON/FMA/bitmask/ccmp passes wired into `arm64_full/lower.zed` (while Clang ARM64 emits 35–69% NEON vector instructions in hot FFT/DCT/motion loops).

### 1.1 Full 20-Benchmark x64 `perf stat` & Hotspot Table (`scale=8`)

| Benchmark | C99 x64 Insns | Zed x64 Insns | Zed/C99 | Output | Top Zed x64 Hot Functions (`perf record -e instructions:u`) | C99 a64 | C99 wasi | Zed wasi (`wasmtime 1`) |
|---|---:|---:|---:|:---:|---|:---:|:---:|:---:|
| `motion_est` | 55,271,936 | 2,152,945,493 | **38.95x** | EXACT | `process_frame` 73.3%, `ldsp_step` 7.7%, `sad_half_d` 7.1%, `sad_half_hv` 5.6% | OK | OK | FAIL (FE) |
| `h264_cabac_residual` | 191,823,695 | 2,721,312,387 | **14.19x** | EXACT | `s1_arr_set_cow_flat_scalar` **17.1%**, `s1_box_set_slow` **16.5%**, `s1_rc_drop*` **15.5%**, `enc_dec` 5.6%, `enc_renorm` 5.6%, `dec_dec` 5.5% | OK | OK | FAIL (FE) |
| `kalman_ekf` | 65,315,753 | 612,107,924 | **9.37x** | EXACT | `mat6_mul_bt` 21.6%, `mat6_mul` 20.7%, `compute_pht_and_s` 15.0%, `joseph_update` 14.9%, `s1_arr_set_cow_flat_scalar` **10.8%** | OK | OK | OK (4.02s, **1.73 GB RSS**) |
| `video_codec_mb` | 85,136,914 | 714,839,073 | **8.40x** | EXACT | `s1_arr_get_checked_other` **12.4%**, `recon_mb` 10.5%, `tx4x4` 9.3%, `dec_bit` 8.5%, `s1_arr_set_trie_scalar_fast` **5.7%**, `s1_arr_set_checked_rc` 4.6% | OK | OK | FAIL (FE) |
| `dsp_stft_phase_vocoder` | 491,389,397 | 4,083,418,335 | **8.31x** | EXACT | `fft_radix2` 39.4%, `s1_arr_set_trie_scalar_fast` **14.7%**, `pv_analyze` 9.8%, `s1_arr_get_checked_other` **9.1%**, `wola_drain` 8.7% | OK | OK | FAIL (FE) |
| `audio_biquad_convolver_fft` | 895,774,641 | 6,817,135,935 | **7.61x** | EXACT | `convolve_channel` 51.9%, `fft512` 38.1%, `apply_biquad_eq` 4.8% | OK | OK | OK (TRAP OOM) |
| `audio_opus_mdct` | 460,809,780 | 2,847,688,324 | **6.18x** | EXACT | `pitch_scan` 25.8%, `s1_arr_set_cow_flat_scalar` **18.2%**, `sin_a` 10.3%, `run_frame` 9.4%, `fft_128` 9.0%, `pvq_adj` 8.9% | OK | OK | FAIL (FE) |
| `audio_pitch_phase_vocoder` | 198,888,819 | 1,203,745,393 | **6.05x** | EXACT | `fft_512` 73.1%, `sin_a` 12.3%, `phase_vocode_bins` 8.2%, `s1_arr_from_words_rc` 2.2% | OK | OK | FAIL (FE) |
| `dct8_codec` | 11,046,366 | 65,215,322 | **5.90x** | EXACT | `zed_main` 49.3%, `dct2d_8x8` 14.4%, `fill_block` 12.7%, `idct2d_8x8` 10.9%, `rle_zigzag_block` 10.9% | OK | OK | OK (0.26s, **96.8 MB RSS**) |
| `lzw_gif_raster_codec` | 59,430,582 | 350,780,599 | **5.90x** | EXACT | `gif_lzw_encode` 27.8%, `raster_bg_and_floor` 15.9%, `s1_rc_drop*` **16.1%**, `decode_emit` 6.3%, `gif_lzw_decode` 5.8% | OK | OK | FAIL (FE) |
| `kalman_slam_ekf_2d` | 292,669,251 | 1,677,858,370 | **5.73x** | EXACT | `update_cov_sym` **91.3%**, `fill_pht` 5.1%, `update_lm` 3.3% | OK | OK | FAIL (FE) |
| `jpeg_baseline` | 52,639,004 | 291,903,898 | **5.55x** | EXACT | `xform1d` 26.7%, `enc_blk` 18.3%, `decode_tile` 17.1%, `dec_blk` 15.3%, `encode_tile` 9.2%, `huff_dec` 5.7% | OK | OK | FAIL (FE) |
| `fft_audio_eq` | 91,860,022 | 473,049,709 | **5.15x** | EXACT | `fft_stage` **66.3%**, `bitrev_permute` 12.0%, `process_spectrum` 9.1%, `synth_hop` 5.7%, `process_frame` 5.6% | OK | OK | FAIL (FE) |
| `fft_stockham_radix4` | 164,181,381 | 841,797,426 | **5.13x** | EXACT | `stockham_r4` **53.8%**, `process_block` 12.6%, `spec_mul_and_ifft` 12.0%, `stockham_r2` 11.4%, `synth_block` 8.1% | OK | OK | OK (TRAP OOM) |
| `png_deflate` | 149,606,805 | 659,008,520 | **4.40x** | EXACT | `find_best_match` 21.1%, `zed_main` 19.2%, `deflate_encode` 15.8%, `png_unfilter_image` 10.6%, `pick_best_filter` 9.4% | OK | OK | FAIL (FE) |
| `audio_fm_poly_synth` | 453,808,378 | 1,808,582,031 | **3.99x** | EXACT | `render_voice_block` 47.8%, `sine_lookup` **40.1%** (12 non-inlined calls!), `reverb_ch` 9.6% | OK | OK | OK (TRAP OOM) |
| `audio_reverb` | 76,744,980 | 305,039,118 | **3.97x** | EXACT | `eq_band_mono` 30.7%, `comb_line` 25.3%, `limit_meter_block` 16.5%, `allpass_line` 16.2%, `synth_block` 10.0% | OK | OK | OK (TRAP OOM) |
| `signal_kalman_ukf_imu` | 262,846,707 | 941,090,782 | **3.58x** | EXACT | `geodesic_mean_q` 15.3%, `predict_cov` 13.8%, `meas_stats` 12.8%, `sin_cos_poly` 12.1%, `s1_rc_drop*` 8.7% | OK | OK | FAIL (FE) |
| `fft2d_conv` | 152,196,311 | 447,075,226 | **2.94x** | EXACT | `fft_row_stage` 50.7%, `apply_spectral_kernel` 14.5%, `bitrev_row` 13.2%, `synth_tile` 11.7% | OK* | OK* | OK (TRAP OOM) |
| `synth_poly_dsp` | 292,614,191 | 743,220,466 | **2.54x** | EXACT | `render_voice_block` 68.4%, `comb_line` 14.9%, `mix_meter_block` 5.8%, `allpass_line` 5.6% | OK | OK | OK (TRAP OOM) |

*\*`fft2d_conv.c` requires `<time.h>` stub for `-nostdinc` cross-compilation.*

### 1.2 Static x64 Codegen Census (Spill Explosion, Missing SIMD, Runtime Call Bloat)

Disassembling the hottest functions across all 20 benchmarks exposes an extraordinary systemic invariant: **~47–52% of all instructions in Zed hot loops are `[rbp-...]` / `[rsp+...]` stack spills & reloads**, while **0% use real 256-bit AVX2 vector arithmetic** (vs. 20–926 AVX2 vector instructions per hot function in GCC C99):

| Benchmark | Hot Function (Zed) | Zed Insns | Stack `[rbp/rsp]` Ops (**%**) | Zed Real SIMD | C99 Insns (`C99 SIMD`) | Dominant Runtime / Cold Calls in Zed Function |
|---|---|---:|---:|---:|---:|---|
| `motion_est` | `process_frame` | 1,710 | **841 (49.2%)** | 0 | 1,522 (**469**) | `s1_int_drop`×37, `s1_int_dup`×12, `s1_int_bitand`×11, `s1_int_add_slow`×10 |
| `h264_cabac_residual` | `enc_dec` | 1,118 | 325 (29.1%) | 0 | 229 (2) | `s1_int_drop`×27, `s1_box_set`×8, `s1_arr_get_checked`×8, `s1_int_dup`×7, `s1_int_add_slow`×5 |
| `h264_cabac_residual` | `dec_dec` | 1,222 | 304 (24.9%) | 0 | 91 (2) | `s1_int_drop`×31, `s1_box_set`×10, `s1_arr_get_checked`×8, `s1_arr_set_checked_rc`×4 |
| `h264_cabac_residual` | `enc_renorm` | 558 | 55 (9.9%) | 0 | 229 (2) | `s1_box_set`×14, `enc_raw`×8, `s1_int_cmp_slow`×5, `s1_rc_drop`×4 |
| `fft_audio_eq` | `fft_stage` | 593 | **303 (51.1%)** | 0* | 439 (**23** YMM) | `s1_arr_get_checked`×6, `s1_arr_set_checked_rc`×4, `s1_box_alloc`×1 |
| `fft_stockham_radix4` | `stockham_r4` | 1,004 | 337 (33.6%) | 0* | 96 (scalar) | `s1_arr_get_checked`×14, `s1_arr_set_checked_rc`×8, `s1_rc_drop_tagged`×8, `s1_arr_empty`×8 |
| `jpeg_baseline` | `xform1d` | 1,008 | 398 (39.5%) | 0* | 427 (**216**) | `s1_arr_get_checked`×8, `s1_arr_set_checked_rc`×8 |
| `jpeg_baseline` | `enc_blk` | **4,061** | **1,115 (27.5%)** | 0* | **125** (0) | `xform1d`×16, `s1_int_drop`×139, `s1_int_sub_slow`×33, `s1_int_bitand`×23, `s1_int_shl`×20 |
| `jpeg_baseline` | `huff_dec` | 910 | 302 (33.2%) | 0 | 86 (0) | `s1_int_drop`×22, `s1_arr_get_checked`×10, `s1_int_dup`×5, `s1_box_alloc`×4 |
| `audio_opus_mdct` | `fft_128` | 919 | 297 (32.3%) | 0* | 621 (**45**) | `s1_arr_get_checked`×14, `s1_arr_set_checked_rc`×4, `s1_int_drop`×4 |
| `audio_opus_mdct` | `pitch_scan` | 335 | **158 (47.2%)** | 0* | 2,366 (**201**) | `s1_int_drop`×5, `s1_arr_get_checked`×2, `s1_int_dup`×2 |
| `dsp_stft_phase_vocoder` | `fft_radix2` | 816 | **385 (47.2%)** | 0* | 1,266 (**35**) | `s1_int_drop`×12, `s1_arr_get_checked`×6, `s1_arr_set_checked_rc`×4, `s1_int_add_slow`×4 |
| `audio_biquad_convolver_fft` | `fft512` | 1,046 | **517 (49.4%)** | 0* | 382 (**20**) | `s1_arr_get_checked`×11, `s1_arr_set_checked_rc`×8 |
| `dct8_codec` | `dct2d_8x8` | 1,740 | **880 (50.6%)** | 0* | 1,816 (**354**) | `s1_arr_get_checked`×16, `s1_arr_set_checked_rc`×16 |
| `kalman_slam_ekf_2d` | `update_cov_sym` | 561 | **289 (51.5%)** | 0* | 2,304 (**183**) | `s1_arr_get_checked`×10, `s1_arr_set_checked_rc`×2 |
| `video_codec_mb` | `tx4x4` | **1,191** | **540 (45.3%)** | 0 | **64** (**34**) | `s1_int_drop`×34, `s1_int_add_slow`×9, `s1_int_sub_slow`×9, `s1_arr_get_checked`×8 |
| `lzw_gif_raster_codec` | `gif_lzw_encode` | 3,012 | 937 (31.1%) | 0 | 1,616 (16) | `s1_int_drop`×65, `s1_rc_drop`×22, `s1_arr_push_rc`×12, `s1_arr_get_checked`×10 |
| `png_deflate` | `find_best_match` | 600 | 227 (37.8%) | 0 | 4,873 (**926**) | `s1_int_drop`×17, `s1_int_cmp_slow`×7, `s1_arr_get_checked`×6 |

*\*Non-zero `xorpd`/`movapd` scalar zeroing/negation instructions exist in Zed FP functions, but zero packed vector arithmetic (`vaddpd`/`vmulpd`/`vpabsd`/`vpaddd`).*

---

## 2. REA Evidence Ledger (Ghidra 12.2 + `inspect-with-objdump`)

All binary observations below are grounded in canonical REA 7.2.0 Evidence IDs generated against the compiled x64 and ARM64 artifacts:

| Target Artifact & Procedure | Tool / Provider | REA Evidence ID | Key Observed Facts |
|---|---|---|---|
| `fft_audio_eq_z_x64` (`symbols`) | `inspect-with-objdump` | `ev_af3d5a66011589bc4675926f60f0790edd19f2f15f42dc5bedf8b2902d4134c0` | Full symbol table; confirms `fft_stage`, `bitrev_permute`, `rt_shim` helpers |
| `fft_audio_eq_z_x64` (`list-procedures`) | Ghidra 12.2 | `ev_e86fc302d86b0c1d63f4f01912a42487bbd1f86bf0c79cd9a150e565fe5bea07` | Complete procedure index for `fft_audio_eq` |
| `fft_audio_eq_z_x64::fft_stage` | Ghidra 12.2 `function` | `ev_3e1690d4df3505bdad9f017634801910b131cc827919d56afce4c2d3511a32ca` | 586 asm insns; 3 callees (`s1_box_alloc`, `s1_arr_get_checked`, `s1_arr_set_checked_rc`); 164 insns/butterfly |
| `fft_audio_eq_z_x64::bitrev_permute` | Ghidra 12.2 `decompile` | `ev_35a72f1c6f4247cedb678691256f384aef25ceee151190a358da438b00dd0ad2` | 451 insns, 186 stack ops; repeated `re`/`im` swap checks |
| `fft_audio_eq_c_x64::fft512` | Ghidra 12.2 `function` | `ev_f2f249de0ddbbd38eebb508a977b7e9b05f85b30f8c813e6a99fc3f7d38f54e6` | 434 asm insns, 0 callees; 4-wide AVX2 `ymm` butterfly (`35` insns/4 butterflies = 8.75 insns/butterfly) |
| `fft_stockham_radix4_z_x64::stockham_r4` | Ghidra 12.2 `function` | `ev_016af1a61806060a8d7b8aa0ddfffea67c4590e3b72120612003ddbd63d48600` | 958 asm insns, 5 callees; reloads & re-validates `tw.re`/`tw.im` struct fields 6× per `k` iteration |
| `fft_stockham_radix4_c_x64::stockham_radix4_stage.constprop.2` | Ghidra 12.2 `decompile` | `ev_cc9b4a6406358e2e8b8ba45f1a27f80c7613df676c2be1c7af08e43b7d2c3ca7` | 96 insns; constant-propagated stride/radix, 0 runtime calls |
| `fft_stockham_radix4_c_arm64.o::stockham_radix4_stage` | Ghidra 12.2 `decompile` | `ev_ad8dc4fd76fab5402b7fbee00ef35010e0603ee49cb47f94a9766dda27afddc3` | 811 ARM64 insns, **288 NEON `v*.2d`** instructions (35.5%), `stp`/`ldp` pairs |
| `h264_cabac_residual_z_x64::enc_dec` | Ghidra 12.2 `function` | `ev_505007f0da6930569834cb5997878cf0a63cbf0b8c677b8571d8c916a658ee11` | 1,118 asm insns, **15 callees** (`s1_int_*`, `s1_box_set`, `s1_arr_*`); inline `puVar18[-2] += 1` forces CoW! |
| `h264_cabac_residual_z_x64::dec_dec` | Ghidra 12.2 `decompile` | `ev_48989609138f3eeb44a670e94d47469cf5dc4c0aa4e298d3ebec1cf4af5267dd` | 1,222 insns; identical `#outOfBounds` union contagion + `s1_box_set`×10 + `s1_int_drop`×31 |
| `h264_cabac_residual_c_x64::dec_decision` | Ghidra 12.2 `decompile` | `ev_64ca988ed73ff71c72874cedcb08bc7b8596597723a7ef1f3dbd9bbf8b370b6c` | 91 insns, direct struct pointer mutation, 0 allocations |
| `h264_cabac_residual_c_arm64.o::enc_renorm` | Ghidra 12.2 `decompile` | `ev_32d51076250091e976d1f3ba9a8837965faf8cdbe072053cd3ac66b8dd3b6e5f` | Compact ARM64 bit-renorm loop with `ubfx`/`lsl`/`csel`, 0 heap/RC ops |
| `jpeg_baseline_z_x64::xform1d` | Ghidra 12.2 `function` | `ev_fa47fe895b34cf772dc0c98994188b021ffe0db4d4c9fa9062aeaa753c6fba93` | 872 asm insns, 398 stack ops, scalar SSE2, 16 checked load/store guards |
| `jpeg_baseline_z_x64::huff_dec` | Ghidra 12.2 `decompile` | `ev_7149c33a5ccc82285a965e680efad1aeb3a028f989aced46dc25461cca92475a` | 910 insns (vs C99 86 insns = 10.6x bloat); `s1_int_drop`×22, `s1_box_alloc`×4 |
| `jpeg_baseline_c_arm64.o::dct2d_8x8` | Ghidra 12.2 `decompile` | `ev_eb4671fbdd84c8c0c1840feed5bb3c9278d4af3912e59e9514d8f082e1ad96ef` | 398 ARM64 insns, **276 NEON `v*.2d`** instructions (69.3%!) |
| `audio_opus_mdct_z_x64::pitch_scan` | Ghidra 12.2 `function` | `ev_a75f73a42a90336ec35a94f56c97e7bfdf0f4b48b93ea71ea837561b7f507af4` | 330 asm insns, 7 callees, 158 stack ops (47.2%) |
| `audio_opus_mdct_z_x64::fft_128` | Ghidra 12.2 `decompile` | `ev_c5b4af3734f6bc3d16ebe0be53bd61dc741dba9772cecb257cf31c6e2feb289e` | Nested `sf(sf(rr, i0, ...), i1, gf(rr, i0) - vr)` forces `rc=2` CoW clone on every butterfly |
| `motion_est_z_x64::process_frame` | Ghidra 12.2 `function` | `ev_876e611e21fa6398d2926ddaa50a4ce62df0dca7ee08cecdc6d12ddf6c7b6144` | 1,710 insns, 841 stack ops; **42 insns/pixel** in 16×16 SAD loop (3 `jo`, 2 bounds checks, 17 spills) |
| `motion_est_c_x64::main` | Ghidra 12.2 `decompile` | `ev_4f87058067ec43e5881d4097265cafec418b79a22fc737dd0d6f67a600aab560` | Full AVX2 unrolled 8-wide `vpsubd` + `vpabsd` + `vpaddd` = **0.5 insns/pixel** |
| `dsp_stft_phase_vocoder::fft_radix2` | `inspect-with-objdump` | `ev_b017a8a8b612064185ff2c08760c361ffbb97a5b495fa0ece0f093cd1e18d659` | 816 insns, 385 stack ops; wide-trie fallback on 1024-pt arrays |
| `audio_biquad_convolver_fft::convolve_channel` | `inspect-with-objdump` | `ev_e98ed2d8c9a86e82975c287a4d1d8979c7ce4104037fd4d2ca4ffbf2f2a38e93` | 1,617 insns, 684 stack ops, 13 checked gets + 10 checked sets |
| `audio_fm_poly_synth::sine_lookup` | `inspect-with-objdump` | `ev_fbedaba1ae47906a7da52a6e9419c85674327103610a5d3cd8d1f116881d3a36` | 166 insns, called 12× per voice block without inlining (40.1% total runtime!) |
| `kalman_ekf::mat6_mul_bt` | `inspect-with-objdump` | `ev_6aabdf1f513a228ecd3eb64a13dda8529c129a8bebdf8df3f1a5fdfc8ad77c5a` | 495 insns, 197 stack ops, 12 checked gets per 6-element dot product |
| `kalman_slam_ekf_2d::update_cov_sym` | `inspect-with-objdump` | `ev_83315a84c488a23da6625a7ece36903fea200935e4232380f29a8f9af86787ae` | 561 insns, **289 stack ops (51.5%)**, 91.3% of total instructions |
| `video_codec_mb::tx4x4` | `inspect-with-objdump` | `ev_23c3c1f71af21f6a1b95f483c5732ba25b000fdeb7607ec8e34da108355fa48f` | 1,191 insns vs C99 64 insns (18.6× code bloat); `s1_int_drop`×34 |
| `lzw_gif_raster_codec::gif_lzw_encode` | `inspect-with-objdump` | `ev_5dee344aaade65838447e8e22ee984ba58688605185391a4e8ac9071e7eb6302` | 3,012 insns, 937 stack ops, `s1_int_drop`×65, `s1_rc_drop`×22 |
| `png_deflate::find_best_match` | `inspect-with-objdump` | `ev_1a7f00de07cbb5d2cd897ea6dabf5e5cfea2f6d5c5d9e73423f77bd7644856b3` | 600 insns, 227 stack ops, `s1_int_drop`×17 vs C99 926 SIMD insns |
| `dct8_codec::dct2d_8x8` | `inspect-with-objdump` | `ev_5a503341da7cf61f778563168c7b2f03ba0069b1bbcd61b9338da06919b1cddb` | 1,740 insns, 880 stack ops (50.6%), 32 checked loads/stores |

---

## 3. Deep-Dive Reverse-Engineering of Top Hotspots

### 3.1 Hotspot A: `motion_est` (`38.95x` — 55.3M vs 2.15B instructions)

**Observed (`ev_876e611e...`, `ev_4f870580...`):**
73.3% of Zed's 2.15B instructions execute inside the innermost 16-pixel SAD loop of `process_frame` (`0x414200..0x4142f1`), which runs **42 x64 instructions per pixel** vs. GCC's **0.5 instructions per pixel** (an **84× per-pixel inner-loop gap**):

```asm
; Zed x64 motion_est::process_frame (0x414200..0x4142f1) — 42 instructions for 1 PIXEL:
41420a: mov  rax, [rbp-0x180]     ; reload c_row
414211: mov  r10, [rbp-0x100]     ; reload cur.is_flat
414218: add  rax, r14
41421b: mov  [rbp-0x188], rax     ; SPILL idx ...
414222: test r10, r10             ; redundant flat check #1 inside depth-4 loop!
414225: je   41487e
41422b: mov  rax, [rbp-0x108]     ; reload cur.len
414232: mov  r11, [rbp-0x188]     ; ... IMMEDIATELY RELOAD idx 2 insns later!
414239: cmp  rax, r11             ; redundant bounds check #1 (outer loop already proved ry+16<=128!)
41423c: jbe  41487e
414242: mov  r10, [rbp-0x110]     ; reload cur.data
414249: mov  rax, [r10+r11*8]
41424d: mov  [rbp-0x188], rax     ; SPILL cur[idx]
; ... identical 13-insn sequence for ref[idx] -> [rbp-0x198] ...
41429e: mov  rax, [rbp-0x188]     ; RELOAD cur[idx]
4142a5: mov  r10, [rbp-0x198]     ; IMMEDIATELY RELOAD ref[idx]
4142ac: sub  rax, r10
4142af: jo   414ebe               ; BigInt overflow check #1 (pixels are 0..255!)
4142b5: mov  [rbp-0x1a0], rax     ; DEAD SPILL!
4142bc: test rax, rax
4142bf: jge  4142d3               ; BRANCHY abs() — blocked if_convert due to `jo`!
4142c1: neg  rax
4142c4: jo   416027               ; BigInt overflow check #2!
4142ca: mov  [rbp-0x190], rax     ; SPILL abs(diff) ...
4142d1: jmp  4142da
4142d3: mov  [rbp-0x190], rax
4142da: mov  rax, [rbp-0x190]     ; ... IMMEDIATELY RELOADED on the VERY NEXT INSN!
4142e1: add  rax, r15
4142e4: jo   414f48               ; BigInt overflow check #3!
```
```asm
; GCC C99 x64 motion_est::main (0x402126..0x402178) — 4 instructions for 8 PIXELS (0.5 insns/pixel):
402126: vmovdqu ymm1, [r15-0xde0]
402137: vpsubd  ymm1, ymm1, [rsi+0x1208]
40215e: vpabsd  ymm1, ymm1
402167: vpaddd  ymm0, ymm0, ymm1
```

**Five compounding root causes reverse-projected to exact compiler lines:**
1. **Linear-scan outer-loop starvation (`zed/backend/x64_full/regalloc.zed:29, 110, 408-420`):**
   - `GPR_POOL_REG` (`regalloc.zed:29`) exposes only **9 GPRs** (`rbx, r12..r15, rdi, rsi, r8, r9`), permanently excluding `rcx` and `rdx`.
   - `depth_w(d)` (`regalloc.zed:110`) saturates at depth 3 (`depth_w(3) == depth_w(4) == 1000`), and `regalloc_fn` (`regalloc.zed:418-420`) multiplies outer-loop `IR[#block_param]` priority by `24` (`1000 * 24 = 24,000`), whereas depth-4 inner-loop non-phi temporaries (`cur_idx`, `ref_idx`, `cv`, `rv`, `abs_diff`) score only `~2,066`. With zero live-range splitting, outer depth-1/2/3 variables (`dy`, `dx`, `best_dx`, `best_dy`, `best_sad`, `row`) monopolize all 9 GPRs, leaving **zero registers** for the depth-4 inner loop (`17` spills/reloads per pixel, including back-to-back store-then-load at `0x4142d3 -> 0x4142da`!).
2. **Array-element interval loss kills `workspace_is_bigint_free` (`zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:348-375`):**
   - Because `cur[idx]` / `ref[idx]` lose their `[0..255]` interval across `fill_cur_mb` / `fill_ref_frame`, `cv - rv`, `-diff`, and `sad + abs` retain `IR_INT_CHECKED` (`jo`), making `workspace_is_bigint_free` return `false` for the whole program.
3. **Uneliminated `jo` blocks branchless `if_convert` (`zed/backend/x64_full/if_convert.zed`):**
   - Because `neg` carries `IR_INT_CHECKED`, `if diff < 0 then -diff else diff` cannot fold into branchless `neg + cmovl` (or `cqo; xor; sub`).
4. **No loop versioning / affine BCE for nested 2D bounds (`zed/selfhost/stage1_driver/ir_opt_licm_arr.zed`, `ir_opt_arr_uniq.zed`):**
   - Even though `process_frame` checked `0 <= ry && ry + 16 <= 128` and `0 <= rx && rx + 16 <= 128` right outside the 16×16 loop (`0x4140e8..0x414184`), the inner loop still checks `is_flat` and `idx <u len` twice per pixel.
5. **No integer SIMD (`vpabsd`/`vpsubd`/`vpaddd`) (`zed/backend/x64_full/simd_avx2.zed:20-41`, `simd_avx2_match.zed:1-40`):**
   - `AVX2_OP` lacks `vpsubd`/`vpabsd`/`vpaddd`/`vpsadbw`, and `try_avx2_auto_dispatch` (`pipeline.zed:120`) only matches standalone 4-block leaf functions, never inner loops inside multi-loop functions; meanwhile `UNROLL_MAX_BODY_OPS = 24` (`ir_opt_pipeline.zed:63`) rejects the bloated 42-insn loop from 4× unrolling.

---

### 3.2 Hotspot B: `h264_cabac_residual` (`14.19x` — 191.8M vs 2.72B instructions)

**Observed (`ev_505007f0...`, `ev_48989609...`, `ev_64ca988e...`):**
`perf` shows **59.8% of all retired instructions are spent inside `rt_shim.c` runtime mutation/RC helpers**:
- `s1_arr_set_cow_flat_scalar` **17.08%** (cloning the entire 128-element `ctx` array on every CABAC bin!)
- `s1_box_set_slow` **16.50%** (cloning the 8-word `Enc`/`Dec` struct AND duping all its RC children on every field update!)
- `s1_rc_drop` (6.03%) + `s1_rc_drop_zero_box_multi` (5.94%) + `s1_rc_drop_zero_nonscalar` (3.54%) = **15.51%**
- `s1_box_set` (2.52%) + `s1_box_take_field` (2.51%) + `s1_arr_get_checked_other` (2.16%) + `memmove` (1.93%) + `s1_box_alloc` (0.88%) + `s1_arr_from_words_rc` (0.77%) = **10.77%**.

Ghidra 12.2 decompilation of `enc_dec` (`ev_505007f0...`, 1,118 insns, **15 callees** vs. C99 `dec_decision` 91 insns) caught both root causes red-handed:

```c
// Ghidra 12.2 decompilation of h264_cabac_residual::enc_dec (ev_505007f0..., lines 53-120):
// (1) Unhandled `#outOfBounds` union tag `(tag, val)` propagates into EVERY arithmetic op:
local_a0 = auVar20._0_8_;
if (local_a0 == 0) { local_90 = auVar20._8_8_ >> 1; } else { local_90 = 0; }
// ... e0.ctx[ci] loaded a SECOND time (no GVN across cold fallback!), then:
if (local_a0 == 0) { if (SEXT816(local_90*4) != ...) goto slow; uVar15 = local_90 * 4; }
// (2) Line 117-120 — THE EXACT MOMENT e0.ctx RC BECOMES 2 BEFORE .set():
puVar18 = (ulong *)param_1[8];                // e0.ctx
if ((puVar18 != (ulong *)0x0) && (puVar18[-2] + 1 != 0)) {
  puVar18[-2] = puVar18[-2] + 1;              // RC++ on e0.ctx -> RC == 2!
}
// Followed by s1_arr_set_checked_rc(ctx, ci, ...) -> 100% CoW clone in s1_arr_set_cow_flat_scalar!
```

**Three root causes reverse-projected:**
1. **Missing overwrite-aware field stealing (`zed/selfhost/stage1_driver/ir_opt_field_steal.zed:56-160`):**
   In `nc = e0.ctx.set(ci, ...); e0 with { l = ..., r = ..., rb = ..., ctx = nc }` (`h264_cabac_residual.zed:171-183`), `e0` is still live when `e0.ctx` is extracted, so `ir_opt_field_steal` refuses to steal `e0.ctx` (it only steals when the owner box is completely dead!). Result: `rc_pass` emits `puVar18[-2] += 1` (`rc=2`) right before `.set()`, forcing a 1,024-byte `memcpy` inside `s1_arr_set_cow_flat_scalar` (`rt_shim.c:5059-5115`) on **every single CABAC bin**!
2. **Multi-field `with` fails fusion when mixed with RC field updates or `rc > 1` (`zed/selfhost/stage1_driver/lower_with.zed:57-97`, `ir_opt_with_fuse.zed:164-199`, `rt_shim.c:2820-2928`):**
   `enc_dec` calls `s1_box_set` 8×, `dec_dec` 10×, `enc_renorm` 14×. Whenever `e0` has `rc > 1` (e.g. borrowed/duped across helper boundaries in `rc_borrow_analyze.zed:160-195`), `s1_box_set` drops into `s1_box_set_slow` (`rt_shim.c:2820`), cloning the entire `Enc`/`Dec` struct AND duping all RC fields (re-poisoning `ctx` and `buf` back to `rc == 2`!).
3. **Unhandled `#outOfBounds` 2-word tagged union + failed `ws_bigint_free` (`zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:76-83, 348-375`):**
   Variable shifts `shl(1, qb)` / `shl(1, k)` fail `shl_i64_safe`, causing `workspace_is_bigint_free == false`, cloning the entire function via `g_s1_bigint_active == 0` (`x64_v3_fastrem_clever_ext.zed`) and keeping 15 runtime callees (`s1_int_bitand`, `s1_int_bitor`, `s1_int_shl`, `s1_int_shr`, `s1_int_drop`×27–31, etc.). Even `xor r14d, r14d; mov ...; test r14, r14; jne` survives un-folded at `0x41880c..0x41881e`!

---

### 3.3 Hotspot C: FFT Butterfly Engines — `fft_audio_eq` (`5.15x`), `fft_stockham_radix4` (`5.13x`), `audio_biquad_convolver_fft` (`7.61x`)

**Observed (`ev_3e1690d4...`, `ev_f2f249de...`, `ev_016af1a6...`, `ev_cc9b4a64...`):**
In `fft_audio_eq::fft_stage` (66.3% of Zed instructions), **one single radix-2 butterfly (`0x40eb80..0x40ee20`) executes 164 instructions** vs. **35 AVX2 instructions for 4 butterflies (8.75 insns/butterfly)** in C99 `fft512` (`0x402aa0..0x402b4e`) — an **18.7× inner-loop instruction gap**:

1. **No loop versioning around hoisted uniqueness/flat checks (`zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed:75-247`):**
   `ir_opt_arr_uniq` hoists header loads (`meta & 0x4008 == 0x4000 && rc == 1`) before the loop, **but instead of cloning a branch-free fast loop body**, it threads a paired `ubp` (`uniq` boolean block-param) through every loop header and store! Consequently, every single butterfly STILL executes:
   - **6 unsigned bounds checks** (`cmp rax, r13; seta al; movzx rax, al; mov [rbp-0x110..0x128], rax; jbe`) — spilling 4 booleans to stack and reloading them before the 4 stores!
   - **10 flat/unique tests** (`test rbx, rbx; je cold` / `test r12, r12; je cold` / `test r15, r15; je cold`)!
   - **Redundant phi stack round-trips** at every store (`0x40ed31`: `mov [rbp-0x130], r9` -> `0x40ed75`: `mov r11, [rbp-0x130]; mov [rbp-0x130], r15; mov [rbp-0x138], r11`)!
2. **Hot-path `f64_to_bits` bitcast spills before `test uniq` (`zed/selfhost/stage1_driver/lower_arr_fast.zed:239, 468-484`):**
   On all 4 butterfly stores (`0x40ed13`, `0x40ed58`, `0x40edb5`, `0x40edf9`), Zed executes `movq rax, xmm1; mov [rbp-0x130], rax` **on the hot path** even though the fast path immediately stores `xmm1` directly via `movsd [r15], xmm1` — the `i64` bitcast is dead except in the untaken cold `s1_arr_set_checked_rc` block!
3. **Missing SIB `[base + idx*8]` folding for `IR[#load_f64]` / `IR[#store_f64]` (`zed/backend/x64_full/lower_ops.zed:99-150`, `stage1_driver/lower_arr_fast.zed:124-136`):**
   Unlike `IR[#load_i64]` (which folds into `mov rax, [r10+r11*8]`), `lower_f64_mem_bitcast_op` and `emit_mem_folded_op` only emit base+disp `movsd`, forcing **10 separate `lea r15, [rsi+r13*8]` instructions per butterfly** (e.g. `0x40ebbb`, `0x40ebed`, `0x40ec34`, `0x40ec66`, `0x40ec98`, `0x40ecca`, `0x40ed28`, `0x40ed6d`, `0x40edca`, `0x40ee0e`) and consuming an extra GPR on every load/store.
4. **Struct-field arrays (`tw.re`, `tw.im`) NOT hoisted by `ir_opt_licm_arr` (`ev_016af1a6...`, `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed:113-135`):**
   Ghidra decompilation of `stockham_r4` (`ev_016af1a6...`, lines 96–150) proves `ir_opt_licm_arr` hoisted `sr` and `si` (direct `IR[#param]`s) but **failed to hoist `tw.re` (`*param_6`) and `tw.im` (`param_6[1]`)** because they are loaded from struct parameter `tw: Tw` inside the `k` loop — re-executing `ptr != NULL`, `(ptr[-1] & 0x4000) != 0`, `len`, and `data_p` loads **6 times per `k` iteration**!
5. **Zero AVX2 vectorization of complex butterflies & missing IV strength reduction (`tw = k * step` emits `imul r13, rdi` every iteration at `0x40eb9b`)** (`zed/backend/x64_full/simd_avx2_match.zed:1-40`, `stage1_driver/ir_opt_slp_f64.zed:103-204`).

---

### 3.4 Hotspot D: CoW Storms, Permanent Wide-Trie Demotion & 26-Insn `f2i` (`audio_opus_mdct`, `kalman_ekf`, `dsp_stft_phase_vocoder`, `video_codec_mb`)

1. **Nested-`sf` Left-to-Right Evaluation Causes CoW Clones in `audio_opus_mdct` (18.21%) & `kalman_ekf` (10.81%):**
   - `audio_opus_mdct.zed:153-154` (`ev_c5b4af37...`): `rr' = sf(sf(rr, i0, gf(rr, i0) + vr), i1, gf(rr, i0) - vr);`
   - `kalman_ekf.zed:197-198`: `b5 = sf(sf(sf(b4, 12, gf(b4, 12) + 0.0004), 19, gf(b4, 19) + 0.0004), 26, gf(b4, 26) + 0.0004);`
   - Because `stage1_driver/lower_expr.zed` evaluates the inner `sf(arr, idx1, ...)` **before** the pure read `gf(arr, idx2)` in the outer call's 3rd argument, `arr` remains live across the inner `sf`, forcing `s1_rc_dup(arr)` (`rc = 2`) and a full array `memcpy` inside `s1_arr_set_cow_flat_scalar` (`rt_shim.c:5059-5115`)!
2. **Permanent Flat -> Trie Demotion on `len > 512` (`dsp_stft_phase_vocoder` 23.8%, `video_codec_mb` 25.9%):**
   - In `rt_shim.c:5069-5071` (`s1_arr_set_cow_flat_scalar`), any `len > 512` array encountering `rc > 1` sets `S1_ARR_AUX_SHARED_COW` (`rt_shim.c:4944-4948`), and on the next shared write `rt_shim.c:4180-4182` / `5857-5859` calls `s1_arr_flat_to_trie` (`rt_shim.c:3682-3686`), **permanently converting the flat buffer into a trie**!
   - Once converted, EVERY subsequent inline fast-path check (`(meta & 0x4008) == 0x4000`) fails forever, routing 100% of loads/stores through out-of-line `s1_arr_get_checked_other` (9.1% / 12.4%) and `s1_arr_set_trie_scalar_fast` (14.7% / 5.7%) — even after the transient `rc == 2` drops back to `rc == 1`!
3. **26-Instruction `int(f64)` (`f2i`) Bloat + `movabs+movq` FP Constants (`audio_opus_mdct::sin_a` 208 insns vs C99 `sin_approx` 82 insns):**
   - `stage1_driver/lower_num_fast.zed:186-199` (`emit_const_folded_f2i`) emits 3 `ucomisd` checks (`!NaN`, `>= -2^63`, `< 2^63`), two `movabs+movq` constants, duplicated `and rdi, rsi; and rdi, r8`, an `#notFinite` tag `cmovne`, and a redundant `cmp tag, 0x6b8d979; cmove` (`0x40cdd2..0x40ce2e`) — forcing 4 callee-saved register pushes (`rbx, r12, r13, r14`) in a leaf math function where C99 emits **1 instruction (`vcvttsd2si rax, xmm2`)**!
   - `zed/backend/x64_full/x64_fp_lower.zed:340-357` (`fast_emit_const_f64`) materializes every non-zero `f64` constant as 2 instructions (`movabs r10, imm64; movq xmmK, r10` = 15 bytes) instead of 1 RIP-relative `vmovsd` / memory-operand `vmulsd xmm1, xmm2, [rip + .rodata]`.

---

### 3.5 Hotspot E: Non-Inlined Hot Helpers & Bit-Buffer BigInt Explosion (`audio_fm_poly_synth`, `jpeg_baseline`, `video_codec_mb`, `lzw_gif_raster_codec`)

- **`audio_fm_poly_synth::sine_lookup` (`ev_fbedaba1...`):** 40.12% of total instructions are spent in out-of-line `sine_lookup` (166 insns, called 12× inside `render_voice_block`; C99 inlines it completely). Blocked by `InlineBudgetConfig(hot_max_ops: 240, warm_max_ops: 120)` (`stage1_driver/ir_opt_pipeline.zed:364-367`) because un-hoisted flat-array check diamonds inflate `sine_lookup`'s IR size above the warm budget (`120` ops) and `render_voice_block` hits `PL[#max_caller_ops] = 3600` (`ir_opt_pipeline.zed:65`)!
- **`jpeg_baseline::enc_blk` (4,061 insns vs C99 125 insns = 32.5× bloat!) & `huff_dec` (`ev_7149c33a...`, 910 insns vs C99 86 insns):** Variable bit-buffer shifts `shl(bitbuf, nbits)` fail `shl_i64_safe` (`ir_opt_bigint_elim_rewrite.zed:76-83`), leaving **139 `s1_int_drop`**, **33 `s1_int_sub_slow`**, **23 `s1_int_bitand`**, **20 `s1_int_shl`** calls inside `enc_blk` + 16 non-inlined calls to `xform1d` (`ev_fa47fe89...`, 26.7% of total instructions!).
- **`video_codec_mb::tx4x4` (`ev_23c3c1f7...`, 1,191 insns vs C99 64 insns = 18.6× bloat!):** C99 compiles the entire 4×4 integer transform into 64 instructions (34 AVX2 vector ops, 0 calls); Zed emits 1,191 instructions (540 stack spills, 34 `s1_int_drop`, 18 `s1_int_{add,sub}_slow`, 16 checked array ops) due to `ws_bigint_free == false` + outer-loop register starvation.

---

## 4. Cross-Architecture Deep Audit: x64 vs ARM64 vs WASI

### 4.1 AArch64 (`zed/backend/arm64_full/` vs Clang `-O3` AArch64)

| Benchmark::Function | Clang ARM64 Insns | Clang ARM64 NEON (`v*.2d`/`4s`) | Pure-Zed `arm64_full` Codegen Characteristics (Traced from Source) |
|---|---:|---:|---|
| `fft_stockham_radix4::stockham_radix4_stage` (`ev_ad8dc4fd...`) | 811 | **288 (35.5%)** | Scalar `d29`/`d30` bounce (**4× ops/arith**), 0 NEON, 0 `ldp`/`stp` callee saves |
| `jpeg_baseline::dct2d_8x8` (`ev_eb4671fb...`) | 398 | **276 (69.3%)** | Scalar `d29`/`d30` bounce, 0 NEON, 16 checked load/store guards |
| `motion_est::main` | 967 | **161 (16.6%)** | **12–16 inline words per checked `sub`/`neg`/`add`**, kills all 20 caller regs! |
| `h264_cabac_residual::enc_renorm` (`ev_32d51076...`) | 109 | 0 (`ubfx`/`csel`) | Inline `adrp+add+ldr+cbnz+bl s1_int_*_slow` on every checked shift/sub |

**Five severe ARM64-specific compiler defects in `zed/backend/arm64_full/`:**
1. **3–4× scratch-register bounce on EVERY ALU and FP instruction (`arm64_full/lower_ops.zed:314-345`, `lower_alu.zed:63-118`):**
   `emit_int_alu` and `emit_fp_op` ALWAYS move operands into fixed scratch registers (`x16`/`x17`/`x8` or `d29`/`d30`/`d31`), compute into `x16`/`d29`, and copy back (`fmov d_dst, d29` / `mov x_dst, x16`) — even when all 3 operands already live in allocated AAPCS64 registers! That alone causes a **3–4× instruction explosion** on every FFT butterfly, DCT, and Kalman matrix multiply on ARM64.
2. **Checked integer ops treated as ABI-clobbering calls (`arm64_full/regalloc.zed:119-120`):**
   `c_now = calls + (if ir_op_is_call(op) || is_bi then 1 else 0)` forces every live variable across any checked `add`/`sub`/`mul`/`neg`/`cmp` out of all 7 caller GPRs (`x9..x15`) and all 13 caller FP regs (`d16..d28`).
3. **Inline 12–16-word BigInt guards with zero out-of-line stubs (`arm64_full/lower_bigint.zed:187-276`):**
   Unlike x64 (which emits out-of-line cold stubs and hoists `g_s1_bigint_active`), `arm64_full/lower_bigint.zed:187-196` emits `adrp + add + ldr + cbnz` inline at **every single checked integer op** plus an inline `bl s1_int_*_slow` right inside the hot loop body!
4. **All ARM64 vector & bit-manipulation passes disconnected from `lower.zed` (`arm64_full/lower.zed:1-46`):**
   `neon_fma.zed`, `neon_slp_ldp.zed`, `neon_sve_swar.zed`, `peephole_neon.zed`, `bitmask_imm.zed`, `ccmp_fuse.zed`, and `fast_rem_bounds.zed` exist in `zed/backend/arm64_full/` with **zero imports or calls from `arm64_full/lower.zed`**!
5. **Single-register prologue/epilogue saves (`arm64_full/lower_ops.zed:143-177, 235-269`) & un-weighted Wimmer–Franz regalloc (`arm64_full/regalloc.zed`):**
   Saves/restores callee `x19..x28` and `d8..d15` one-by-one with `STR`/`LDR` instead of `STP`/`LDP` pairs, and lacks loop-depth weighting.

### 4.2 WASI (`wasm32-wasi`: live `zedc` WAMI output + Pure-Zed `zed/backend/wasm_full/` vs Clang WASI)

| Benchmark | Zed WASI Funcs | Zed WASI Static `call`s | C99 WASI Funcs | C99 WASI Static `call`s | Zed WASI SIMD128 | `wasmtime <bin> 1` Runtime Result |
|---|---:|---:|---:|---:|---:|---|
| `fft_stockham_radix4` | 111 | **2,915** | 3 | **9** | 0 | **TRAP `unreachable` in `func[4]` (4 GiB linear OOM!)** |
| `fft2d_conv` | 103 | **2,045** | 3 | **22** | 0 | **TRAP `unreachable` in `func[4]` (OOM)** |
| `audio_biquad_convolver_fft` | 104 | **3,378** | 5 | **17** | 0 | **TRAP `unreachable` in `func[4]` (OOM)** |
| `audio_fm_poly_synth` | 115 | **3,775** | 2 | **6** | 0 | **TRAP `unreachable` in `func[4]` (OOM)** |
| `audio_reverb` | 110 | **2,443** | 1 | **4** | 0 | **TRAP `unreachable` in `func[4]` (OOM)** |
| `synth_poly_dsp` | 114 | **3,176** | 2 | **7** | 0 | **TRAP `unreachable` in `func[4]` (OOM)** |
| `dct8_codec` | 111 | **2,628** | 1 | **8** | 0 | OK: `0.26s`, **96.8 MB RSS** |
| `kalman_ekf` | 118 | **3,699** | 4 | **28** | 0 | OK: `4.02s`, **1.73 GB RSS** (2,000 ticks!) |

**Root causes in BOTH live WASI (`zedc` WAMI) and Pure-Zed `zed/backend/wasm_full/`:**
1. **Catastrophic per-`f64` heap boxing on a never-freeing bump heap (Live `zedc --target wasm32-wasi`):**
   Disassembly via `wasm2wat` of `fft_stockham_radix4_z_wasi.wasm` reveals that `func[96]` (`stockham_r4`) executes 39 `f64` ops (`17 f64.mul + 11 f64.add + 11 f64.sub`), wrapped in **78 calls to `func[26]` (`unbox_f64`)** and **39 calls to `func[28]` (`box_f64`)**:
   ```wat
   ;; func[28] (box_f64) -> calls func[9] -> calls func[4] (bump-allocates 16 bytes, NEVER freed!):
   (func (;28;) (param f64) (result i64)
     f64.const nan; local.get 0; local.get 0; local.get 0; f64.ne; select
     i64.reinterpret_f64; i64.const 10; call 9)
   ```
   Every single radix-4 butterfly leaks **624+ bytes of permanent linear memory** (`func[4]` traps `unreachable` at `4,294,967,280` bytes), crashing 6/8 benchmarks at `scale=1`! By contrast, Clang WASI `stockham_radix4_stage` declares **18 unboxed `f64` locals**, **0 calls**, and **0 heap allocations**.
2. **Checked integer ops disable the entire superoptimizer (`zed/backend/wasm_full/lower.zed:86`):**
   `f_opt = if has_bi_fn then f else superopt_zir_func(f);` — a single checked `i64` op anywhere in a function completely turns off `superopt_zir_func` for the entire function!
3. **22-instruction checked `add`/`sub` and `i64.div_s`-per-multiply (`zed/backend/wasm_full/lower_bigint.zed:133-215`):**
   `lower_wasm_checked_add_sub` emits 22 Wasm ops + 2 nested `if/else` per `add`/`sub`, and `lower_wasm_checked_mul` emits a full 64-bit **`i64.div_s` (`r / a != b`) on every checked multiply**!
4. **Zero SIMD128 (`f64x2`/`i32x4`) lowering wired into `wasm_full/lower.zed`:**
   `simd128_lower.zed` and `wasm_simd128_opt.zed` are standalone test/facade emitters only (`wasm_full/facade.zed:50-57, 132-133`), never invoked by `lower_zir_func`.

---

## 5. Master Reverse-Projection Table (Waste -> Exact Compiler `file:line` -> Fix -> Savings)

| # | Waste Pattern (Measured Impact) | Exact Compiler `file:line` & Function | Concrete Fix Mechanism | Est. Instruction Savings |
|---|---|---|---|---|
| **1** | **~50% stack spills in hot loops** (`motion_est` 841, `dct8` 880, `fft_stage` 303, `update_cov_sym` 289) | `zed/backend/x64_full/regalloc.zed:29` (`GPR_POOL_REG`), `:110` (`depth_w`), `:408-420` (`regalloc_fn`); `stage1_driver/compiler.zed:36` (`COMP_SPEC`); `x64_full/liveness.zed:346-393` | (a) Add `rcx`/`rdx` to `GPR_POOL_REG` (+2 GPRs -> 11 total, avoiding shift/div clobbers); (b) don't saturate `depth_w(d)` at `d=3` and cap outer-loop `block_param` boost vs deeper inner-loop temps; (c) split live ranges across loop boundaries; (d) allow `is_cold_preserving_call` on `f64` returns / 5-arg cold stubs so cold calls never set `crosses_call=1` on hot loop XMMs. | **-35% to -55%** across all 20 benchmarks (especially `motion_est`, `fft_*`, `kalman_*`, `dct8`) |
| **2** | **Loop-carried uniqueness / bounds checks + hot `f64_to_bits` spills + unhoisted struct-field arrays** (`fft_stage` 164 insns/butterfly, `stockham_r4` 6× `tw` re-checks) | `zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed:75-247` (`emit_pre`, `emit_blk`); `stage1_driver/lower_arr_fast.zed:239, 468-484`; `stage1_driver/ir_opt_licm_arr.zed:113-135` (`arr_ro`) | (a) **Loop-version** hoisted `arr_uniq` + `arr_licm` loops into a single preheader check (`re_uniq && im_uniq && tw_flat && max_idx < len`) jumping to a **0-branch, 0-bounds-check, 0-`ubp`-phi** fast loop body; (b) sink `IR[#f64_to_bits]` strictly into the cold `s1_arr_set_checked_rc` block; (c) allow `ir_opt_licm_arr` to hoist loop-invariant `load_i64(param, field_off)` struct-field arrays (`tw.re`, `tw.im`). | **-45% to -65%** on `fft_audio_eq`, `fft_stockham_radix4`, `audio_biquad_convolver_fft`, `dct8_codec`, `kalman_ekf`, `kalman_slam_ekf_2d` |
| **3** | **CoW array clones & `s1_box_set_slow` & permanent `len > 512` trie demotion** (`h264` **59.8%**, `video_codec_mb` **25.9%**, `dsp_stft` **23.8%**, `opus_mdct` **18.2%**, `kalman_ekf` **10.8%**) | `stage1_driver/ir_opt_field_steal.zed:56-160`; `stage1_driver/lower_expr.zed` (arg eval order); `stage1_driver/lower_with.zed:57-97`; `stage1_driver/ir_opt_with_fuse.zed:164-199`; `stage1_driver/rt_shim.c:3682-3686, 4180-4182, 4944-4948, 5059-5071` | (a) **Overwrite-aware field stealing** for `nc = s.arr.set(...); s with { ..., arr = nc }`: emit `take_field` (`s.arr = NULL`) before `.set()` so `arr.rc == 1` in-place; (b) **Re-order pure `gf(a, j)` reads above inner `sf(a, i, ...)`** in nested `sf(sf(a, ...), ...)` chains; (c) Fuse multi-field `with` updates on unique boxes into one `rc == 1` check + direct stores; (d) Raise flat-array CoW threshold in `rt_shim.c` (`512 -> 4096`) and require N>=4 persistent shared writes (not 1 transient dup!) before trie demotion, or re-flatten when `rc == 1`. | **-55% to -70%** on `h264_cabac_residual`; **-25% to -35%** on `dsp_stft_phase_vocoder`, `video_codec_mb`, `audio_opus_mdct`, `kalman_ekf` |
| **4** | **All-or-nothing `workspace_is_bigint_free` failure + `#outOfBounds` union contagion** (`motion_est` 3 `jo`/px + branchy `abs`, `jpeg::enc_blk` 4,061 insns, `tx4x4` 1,191 insns) | `stage1_driver/ir_opt_bigint_elim_rewrite.zed:76-83` (`shl_i64_safe`), `:348-375` (`workspace_is_bigint_free`); `stage1_driver/ir_opt_int_range.zed`; `x64_full/if_convert.zed` | (a) Switch from all-or-nothing whole-program `ws_bigint_free` to **per-SCC / per-function** BigInt-freedom + masked-shift (`bitAnd(shl(x, k), mask)` / `0 <= k < 64`) rules in `compute_mod64_safe`; (b) Propagate `[0..255]` / clamped-write `[lo, hi]` element intervals per array allocation site (`fill_ref_frame`, `fill_cur_mb`); (c) Strip `IR_INT_CHECKED` inside proven-bounded loops so `if_convert` folds `abs()` into `neg + cmovl`; (d) Fold dead `tag == 0` checks (`xor r14d, r14d; test r14, r14`) in `ir_opt_sccp` / `x64_peephole`. | **-40% to -60%** on `motion_est`, `h264_cabac_residual`, `jpeg_baseline`, `video_codec_mb`, `lzw_gif_raster_codec`, `png_deflate` |
| **5** | **Missing AVX2/NEON/SIMD128 vectorization + missing `movsd` SIB folding + `f2i` 26-insn bloat + inline budget** | `x64_full/simd_avx2.zed:20-41`; `x64_full/simd_avx2_match.zed:1-40`; `stage1_driver/ir_opt_slp_f64.zed:103-204`; `stage1_driver/ir_opt_pipeline.zed:63, 364-367`; `x64_full/lower_ops.zed:99-150`; `stage1_driver/lower_num_fast.zed:186-199`; `x64_full/x64_fp_lower.zed:340-357` | (a) Once Fix #2 versions loops into single-block bodies, raise `UNROLL_MAX_BODY_OPS` (`24 -> 64`) and vectorize 4×`f64` butterflies/DCT/Kalman + 8×`i32` SAD (`vpsubd`+`vpabsd`+`vpaddd`) in `simd_avx2`; (b) Add SIB `[base + idx*8]` addressing to `lower_f64_mem_bitcast_op` / `emit_mem_folded_op` (saves 10 `lea`s/butterfly); (c) Fast-path `int(f64) else #notFinite -> 0` using `cvttsd2si` + single `0x8000000000000000` indefinite sentinel check (26 insns -> 4 insns!); (d) Load non-zero `f64` constants via RIP-rel `.rodata` (`vmovsd`); (e) Raise `warm_max_ops` (`120 -> 220`) for leaf array-lookup/1D-transform helpers (`sine_lookup`, `xform1d`, `enc_raw`). | **3× to 6×** additional speedup on `motion_est`, `fft_*`, `dct8`, `jpeg`, `kalman_*`, `audio_fm_poly_synth` |
| **6** | **ARM64 scratch bounce (`x16/x17`, `d29/d30`), inline BigInt call clobbers, unwired NEON** | `arm64_full/lower_ops.zed:143-177, 314-345`; `arm64_full/lower_alu.zed:63-118`; `arm64_full/regalloc.zed:119-120`; `arm64_full/lower_bigint.zed:187-276`; `arm64_full/lower.zed:1-46` | (a) Emit 3-address AArch64 ALU/FP instructions directly onto allocated physical registers `(rd, rn, rm)` instead of bouncing through `x16`/`x17`/`d29`/`d30`; (b) Emit out-of-line preserving cold stubs for checked int ops and remove `is_bi` from `call_pfx` in `regalloc.zed:119`; (c) Wire `neon_slp_ldp`, `neon_fma`, `bitmask_imm`, `ccmp_fuse`, and `STP`/`LDP` prologue pairs into `arm64_full/lower.zed`. | **~4× to 6×** fewer instructions on AArch64 across all 20 benchmarks |
| **7** | **WASI per-`f64` heap boxing OOM trap + disabled `superopt_zir_func` + `i64.div_s` per checked mul** | Live `zedc --target wasm32-wasi` (`func[28]`/`func[9]`/`func[4]`); `wasm_full/lower.zed:86`; `wasm_full/lower_bigint.zed:133-215` | (a) Unbox typed `f64` and `i64` SSA locals & flat `[f64]` linear arrays in WASI codegen (eliminating `func[28]` heap-boxing + 4 GiB bump-heap OOM on 6/8 benchmarks!); (b) Run `superopt_zir_func` on non-checked ops even when `has_bi_fn == true` (`wasm_full/lower.zed:86`); (c) Replace `i64.div_s` overflow check in `lower_wasm_checked_mul` with 32-bit half-product / `i64.clz` fast check; (d) Wire `simd128_lower.zed` `f64x2`/`i32x4` into `wasm_full/lower.zed`. | **>20× speedup + fixes 6/8 OOM crashes** on WASI (`kalman_ekf` 1.73 GB -> <1 MB RSS) |

---

## 6. Top-5 Highest-ROI Implementation Order

1. **P0 — Loop Versioning (`ir_opt_arr_uniq` + `ir_opt_licm_arr`) + `f64` SIB Addressing + Sink `f64_to_bits`:** Collapses single-iteration butterfly/matrix loop bodies by **2–3×** AND makes them single-block straight-line loops eligible for 4× unrolling and SIMD.
2. **P0 — Overwrite-Aware Field Stealing (`ir_opt_field_steal`) + Pure-Read Hoisting in Nested `sf(...)` + `rt_shim.c` Trie Threshold (`512 -> 4096` / delayed demotion):** Eliminates **59.8%** runtime waste in `h264_cabac_residual`, **23.8–25.9%** trie waste in `dsp_stft_phase_vocoder`/`video_codec_mb`, and **10.8–18.2%** CoW waste in `audio_opus_mdct`/`kalman_ekf`.
3. **P0 — Register Allocator Loop-Depth Priority + `rcx`/`rdx` Pool + Live-Range Splitting (`x64_full/regalloc.zed`, `arm64_full/lower_ops.zed` direct 3-addr):** Cuts ~50% stack spill traffic across all 20 x64 benchmarks and removes the 4× scratch-bounce on ARM64.
4. **P1 — Per-Function/SCC BigInt Elimination + Array-Element Range Inference (`ir_opt_bigint_elim_rewrite.zed`) + Fast `f2i` Sentinel (`lower_num_fast.zed`):** Unlocks branchless `cmov` `abs()`, collapses `motion_est` / `jpeg::enc_blk` / `video_codec_mb::tx4x4`, and stops BigInt code-size doubling across x64, ARM64, and WASM.
5. **P1 — WASI Unboxed `f64`/`i64` Locals (fixing 6/8 OOM traps!) + Real Inner-Loop AVX2/NEON/SIMD128 Vectorization (`simd_avx2`, `arm64_full/neon_*`, `wasm_full/simd128_*`):** Closes the final 4–8× SIMD gap on `motion_est`, `fft_*`, `dct8`, `jpeg`, and `kalman_*`, projecting the 20-benchmark x64 geomean from **6.13× down to ~1.5–1.9×**.
