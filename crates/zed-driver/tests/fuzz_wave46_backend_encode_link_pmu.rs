//! Wave 46 Adversarial Differential Fuzzer for Pure-Zed Native Backends & Linkers:
//! `zed/backend/{x64_full,arm64_full,wasm_full,link}/**`.
//!
//! 1. Generates 440+ deterministic adversarial instruction sequences, immediate bitmasks,
//!    signed branch displacements at exact `rel8`/`rel32`/`imm19`/`imm26` boundary edges,
//!    and ELF64/Mach-O/PE32+/Wasm relocation tables; verifies `decode(encode(i)) == i`
//!    round-trips, fail-closed overflow rejection, zero panics, and exact byte/word parity
//!    against independent Rust encoder/linker checks.
//! 2. Verifies `< 1 MB` 4-way stripped ELF parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//!    == stripped AOT ELF < 1 MB`, `0` compiler/debug/RPATH symbols, `ZED_RT_ASSERT_UNIQUE=1`,
//!    `live_objects() == 0`, `unique_poison_trips() == 0`), Core-0 hardware-PMU `1x -> 8x`
//!    scaling, and fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "wave46_fuzz/arm64_fuzz.rs"]
mod arm64_fuzz;
#[path = "wave46_fuzz/harness.rs"]
mod harness;
#[path = "wave46_fuzz/link_fuzz.rs"]
mod link_fuzz;
#[path = "wave46_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave46_fuzz/wasm_fuzz.rs"]
mod wasm_fuzz;
#[path = "wave46_fuzz/x64_fuzz.rs"]
mod x64_fuzz;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_four_way_backend};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn wave46_01_x64_full_adversarial_roundtrip_rel8_rel32_parity() -> TestRes {
    x64_fuzz::run_x64_adversarial_fuzz()
}

#[test]
fn wave46_02_arm64_full_adversarial_bitmask_imm19_imm26_parity() -> TestRes {
    arm64_fuzz::run_arm64_adversarial_fuzz()
}

#[test]
fn wave46_03_wasm_full_adversarial_leb128_sections_validate_parity() -> TestRes {
    wasm_fuzz::run_wasm_adversarial_fuzz()
}

#[test]
fn wave46_04_link_adversarial_elf64_macho_pe32_wasm_relocs_parity() -> TestRes {
    link_fuzz::run_link_adversarial_fuzz()
}

#[test]
fn wave46_05_four_way_stripped_elf_parity_all_four_backends() -> TestRes {
    let x64_src = r#"
import branch_relax.{test_x64_branch_relax_exact_boundaries};
import decode.{decode_inst};
import encode.{encode_inst};
import inst.{mk_inst, x64_inst_eq};
main() -> int {
  ins = mk_inst(62, 0, 0, 0, 0, 0, 2147483647, 0);
  ok = match encode_inst(ins) {
    #invalidInst -> false,
    bs -> match decode_inst(bs, 0) {
      #decodeError -> false,
      d -> d.next_off == bs.len && x64_inst_eq(d.inst, ins),
    },
  };
  if ok && test_x64_branch_relax_exact_boundaries() then 4601 else 0
}
"#;
    let s1 = verify_four_way_backend("x64_full", "w46_x64_4way", x64_src, 4601)?;

    let arm_src = r#"
import bitmask_imm.{decode_bitmask_imm64, encode_bitmask_imm64_signed};
import decode.{decode_word, inst_eq};
import encode.{encode_inst, mk_inst};
main() -> int {
  ins = mk_inst(65, 0, 0, 0, 0, 134217724, 0, 0);
  w = encode_inst(ins);
  ok_i = w >= 0 && inst_eq(decode_word(w), ins);
  ok_b = match encode_bitmask_imm64_signed(6148914691236517205) {
    #invalidMask -> false,
    bm -> match decode_bitmask_imm64(bm) {
      #invalidMask -> false,
      v -> v == 6148914691236517205,
    },
  };
  if ok_i && ok_b then 4602 else 0
}
"#;
    let s2 = verify_four_way_backend("arm64_full", "w46_arm64_4way", arm_src, 4602)?;

    let wasm_src = r#"
import leb128.{decode_sleb32, encode_sleb32};
import sections.{wasm_core_header};
import validate_mod.{parse_wasm_module_meta};
main() -> int {
  ok_l = match encode_sleb32(-2147483648) {
    #lebBoundsError -> false,
    bs -> match decode_sleb32(bs, 0) {
      #lebDecodeError -> false,
      d -> d.value == -2147483648 && d.next_pos == bs.len,
    },
  };
  if ok_l && parse_wasm_module_meta(wasm_core_header()).ok then 4603 else 0
}
"#;
    let s3 = verify_four_way_backend("wasm_full", "w46_wasm_4way", wasm_src, 4603)?;

    let link_src = r#"
import elf64_link.{elf64_link};
import reloc_apply.{reloc_patch};
import unit_image.{UI_SEC, ui_add_atom, ui_set_entry, unit_image_new};
main() -> int {
  img = ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "_start", UI_SEC[#text], [184, 60, 0, 0, 0, 15, 5], 16, 0), 0);
  bs = elf64_link(img) else #linkError -> [];
  rej = match reloc_patch([0, 0, 0, 0], 0, 4096, 1, 4096 + 2147483648, 0) {
    #relocOverflow -> true,
    _ -> false,
  };
  if bs.len > 400 && rej then 4604 else 0
}
"#;
    let s4 = verify_four_way_backend("link", "w46_link_4way", link_src, 4604)?;

    eprintln!(
        "[wave46-4way] ALL 4 BACKENDS PASS | stripped AOT ELF sizes: x64={} B, arm64={} B, wasm={} B, link={} B (all < 1 MB, 0 compiler/debug/RPATH symbols, poison=0, live=0)",
        s1, s2, s3, s4
    );
    Ok(())
}

#[test]
fn wave46_06_core0_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
