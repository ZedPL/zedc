/*
 * Compact ELF64 Section-Table + DWARF .eh_frame CFA / ULEB128 / SLEB128
 * Call-Frame Instruction Bytecode Decoder & Stack Unwinder Simulator.
 *
 * Reference C99 implementation matching sys_elf_dwarf_ehframe_sim.zed bit-for-bit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
    DEFAULT_SCALE = 1,
    MAX_SCALE = 8,
    BASE_ROUNDS = 48,
    FUNCS_PER_ROUND = 32,
    UNWINDS_PER_ROUND = 16,
    IMG_CAP = 8192,
    N_SECTIONS = 5,
    EH_HDR_SIZE = 64,
    SHDR_SIZE = 64,
    TEXT_VADDR = 0x401000,
    NUM_REGS = 17,
    REG_RBX = 3,
    REG_RBP = 6,
    REG_RSP = 7,
    REG_R12 = 12,
    REG_R13 = 13,
    REG_R14 = 14,
    REG_R15 = 15,
    REG_RIP = 16,
    RULE_UNDEF = 0,
    RULE_SAME = 1,
    RULE_OFFSET = 2,
    RULE_REG = 3,
    STATE_STACK_MAX = 4,
    STATE_STRIDE = 36, /* cfa_reg, cfa_off, 17 rule_kind, 17 rule_val */
    STACK_WORDS = 512,
    STACK_BASE = 0x700000,
    ROOT_RIP = 0x1000
};

typedef struct {
    uint32_t hi;
    uint32_t lo;
} Fnv64;

typedef struct {
    int64_t elf_bytes;
    int64_t sections;
    int64_t fdes;
    int64_t cfa_ops;
    int64_t uleb_cnt;
    int64_t sleb_cnt;
    int64_t unwinds;
    int64_t frames;
    int64_t regs_restored;
    Fnv64 chk;
} Stats;

typedef struct {
    int text_off;
    int text_vaddr;
    int eh_off;
    int eh_size;
    int hdr_off;
    int hdr_size;
    int fde_count;
    int cie_off;
    int cie_code_align;
    int cie_data_align;
    int cie_ra_reg;
    int cie_insns_off;
    int cie_insns_end;
} ElfInfo;

typedef struct {
    int cfa_reg;
    int cfa_off;
    int rkind[NUM_REGS];
    int rval[NUM_REGS];
    int sp;
    int stack[STATE_STACK_MAX * STATE_STRIDE];
} CfaState;

static uint32_t xorshift32(uint32_t s) {
    uint32_t x = s == 0 ? 2463534242u : s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

static Fnv64 fnv64_u32(Fnv64 h, uint32_t v) {
    uint64_t hi = h.hi;
    uint64_t lo = h.lo;
    for (int k = 0; k < 4; k++) {
        uint64_t xlo = lo ^ ((v >> (k * 8)) & 255u);
        uint64_t tlo = xlo * 435u;
        hi = (hi * 435u + xlo * 256u + (tlo >> 32)) & 0xffffffffu;
        lo = tlo & 0xffffffffu;
    }
    Fnv64 out = {(uint32_t)hi, (uint32_t)lo};
    return out;
}

static int put_u16(uint8_t *b, int p, int v) {
    b[p] = (uint8_t)(v & 255);
    b[p + 1] = (uint8_t)((v >> 8) & 255);
    return p + 2;
}

static int put_u32(uint8_t *b, int p, uint32_t v) {
    b[p] = (uint8_t)(v & 255u);
    b[p + 1] = (uint8_t)((v >> 8) & 255u);
    b[p + 2] = (uint8_t)((v >> 16) & 255u);
    b[p + 3] = (uint8_t)((v >> 24) & 255u);
    return p + 4;
}

static int put_u64(uint8_t *b, int p, uint64_t v) {
    p = put_u32(b, p, (uint32_t)(v & 0xffffffffu));
    return put_u32(b, p, (uint32_t)((v >> 32) & 0xffffffffu));
}

static int put_uleb(uint8_t *b, int p, uint32_t v) {
    do {
        uint8_t byte = (uint8_t)(v & 0x7fu);
        v >>= 7;
        if (v != 0) byte |= 0x80u;
        b[p++] = byte;
    } while (v != 0);
    return p;
}

static int put_sleb(uint8_t *b, int p, int32_t v) {
    int more = 1;
    while (more) {
        uint8_t byte = (uint8_t)(v & 0x7f);
        int32_t next = (v < 0) ? -((-v + 127) / 128) : (v / 128);
        /* Arithmetic shift right by 7 matching two's complement */
        if ((next == 0 && (byte & 0x40) == 0) || (next == -1 && (byte & 0x40) != 0)) {
            more = 0;
        } else {
            byte |= 0x80u;
        }
        b[p++] = byte;
        v = next;
    }
    return p;
}

static uint32_t get_u16(const uint8_t *b, int p) {
    return (uint32_t)b[p] | ((uint32_t)b[p + 1] << 8);
}

static uint32_t get_u32(const uint8_t *b, int p) {
    return (uint32_t)b[p] | ((uint32_t)b[p + 1] << 8) | ((uint32_t)b[p + 2] << 16)
        | ((uint32_t)b[p + 3] << 24);
}

static int read_uleb(const uint8_t *b, int p, int end, int *out_val) {
    uint32_t res = 0;
    int shift = 0;
    while (p < end && shift < 28) {
        uint8_t byte = b[p++];
        res |= (uint32_t)(byte & 0x7fu) << shift;
        if ((byte & 0x80u) == 0) break;
        shift += 7;
    }
    *out_val = (int)res;
    return p;
}

static int read_sleb(const uint8_t *b, int p, int end, int *out_val) {
    uint32_t res = 0;
    int shift = 0;
    uint8_t byte = 0;
    while (p < end && shift < 28) {
        byte = b[p++];
        res |= (uint32_t)(byte & 0x7fu) << shift;
        shift += 7;
        if ((byte & 0x80u) == 0) break;
    }
    if (shift < 32 && (byte & 0x40u) != 0) {
        res |= (~0u) << shift;
    }
    *out_val = (int)(int32_t)res;
    return p;
}

static void write_shdr(
    uint8_t *b, int p, int name_off, int type, int flags, int addr, int off, int size
) {
    for (int i = 0; i < SHDR_SIZE; i++) b[p + i] = 0;
    put_u32(b, p + 0, (uint32_t)name_off);
    put_u32(b, p + 4, (uint32_t)type);
    put_u64(b, p + 8, (uint64_t)flags);
    put_u64(b, p + 16, (uint64_t)addr);
    put_u64(b, p + 24, (uint64_t)off);
    put_u64(b, p + 32, (uint64_t)size);
    put_u64(b, p + 48, 8);
}

static int build_elf_image(
    uint8_t *img, uint32_t seed, int *func_pc, int *func_len, int *func_frame_sz, int *func_use_fp,
    int *func_mask
) {
    for (int i = 0; i < IMG_CAP; i++) img[i] = 0;
    /* .shstrtab bytes: "\0.text\0.eh_frame\0.eh_frame_hdr\0.shstrtab\0" */
    static const char shstr[] = "\0.text\0.eh_frame\0.eh_frame_hdr\0.shstrtab";
    const int shstr_len = (int)sizeof(shstr);
    const int text_off = 64;
    int text_cur = 0;
    uint32_t rng = seed;

    for (int i = 0; i < FUNCS_PER_ROUND; i++) {
        rng = xorshift32(rng);
        int flen = 48 + (int)(rng & 63u) * 4;
        int fsz = 32 + (int)((rng >> 6) & 7u) * 16;
        int use_fp = (int)((rng >> 9) & 1u);
        int mask = (int)((rng >> 10) & 31u);
        func_pc[i] = TEXT_VADDR + text_cur;
        func_len[i] = flen;
        func_frame_sz[i] = fsz;
        func_use_fp[i] = use_fp;
        func_mask[i] = mask;
        text_cur += flen;
    }
    int text_size = text_cur;
    int eh_off = text_off + 64; /* compact stub .text bytes in image */
    int p = eh_off;

    /* Write CIE at eh_off */
    int cie_len_pos = p;
    p = put_u32(img, p, 0); /* length placeholder */
    p = put_u32(img, p, 0); /* cie_id = 0 */
    img[p++] = 1;           /* version = 1 */
    img[p++] = 'z';
    img[p++] = 'R';
    img[p++] = 0;
    p = put_uleb(img, p, 1);  /* code_alignment_factor = 1 */
    p = put_sleb(img, p, -8); /* data_alignment_factor = -8 */
    p = put_uleb(img, p, REG_RIP);
    p = put_uleb(img, p, 1);    /* aug_len = 1 */
    img[p++] = 0x1b;            /* fde encoding */
    img[p++] = 0x0c;            /* DW_CFA_def_cfa */
    p = put_uleb(img, p, REG_RSP);
    p = put_uleb(img, p, 8);
    img[p++] = (uint8_t)(0x80 | REG_RIP); /* DW_CFA_offset(rip, 1) */
    p = put_uleb(img, p, 1);
    while (((p - eh_off) & 3) != 0) img[p++] = 0x00;
    put_u32(img, cie_len_pos, (uint32_t)(p - cie_len_pos - 4));

    /* Write FDEs */
    int fde_offs[FUNCS_PER_ROUND];
    static const int callee_regs[5] = {REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15};
    for (int i = 0; i < FUNCS_PER_ROUND; i++) {
        fde_offs[i] = p;
        int fde_len_pos = p;
        p = put_u32(img, p, 0);
        int cie_ptr_pos = p;
        p = put_u32(img, p, (uint32_t)(cie_ptr_pos - eh_off));
        p = put_u32(img, p, (uint32_t)(func_pc[i] - TEXT_VADDR));
        p = put_u32(img, p, (uint32_t)func_len[i]);
        p = put_uleb(img, p, 0); /* aug_len = 0 */

        int cur_cfa = 8;
        int slot = 1; /* CFA - 8 holds RIP */
        img[p++] = (uint8_t)(0x40 | 4); /* DW_CFA_advance_loc 4 */
        if (func_use_fp[i]) {
            cur_cfa += 8;
            slot += 1;
            img[p++] = 0x0e; /* DW_CFA_def_cfa_offset */
            p = put_uleb(img, p, (uint32_t)cur_cfa);
            img[p++] = (uint8_t)(0x80 | REG_RBP);
            p = put_uleb(img, p, (uint32_t)slot);
            img[p++] = (uint8_t)(0x40 | 3); /* advance 3 */
            img[p++] = 0x0d;                /* DW_CFA_def_cfa_register */
            p = put_uleb(img, p, REG_RBP);
        } else {
            cur_cfa += func_frame_sz[i];
            img[p++] = 0x13; /* DW_CFA_def_cfa_offset_sf */
            p = put_sleb(img, p, -(cur_cfa / 8));
        }
        img[p++] = 0x02; /* DW_CFA_advance_loc1 */
        img[p++] = 6;
        for (int k = 0; k < 5; k++) {
            if (((func_mask[i] >> k) & 1) != 0) {
                slot += 1;
                if (k == 4) {
                    img[p++] = 0x11; /* DW_CFA_offset_extended_sf */
                    p = put_uleb(img, p, (uint32_t)callee_regs[k]);
                    p = put_sleb(img, p, slot);
                } else {
                    img[p++] = (uint8_t)(0x80 | callee_regs[k]);
                    p = put_uleb(img, p, (uint32_t)slot);
                }
            }
        }
        /* Mid-function remember/restore cold-path split */
        int mid_delta = func_len[i] - 24;
        if (mid_delta > 0) {
            img[p++] = 0x03; /* DW_CFA_advance_loc2 */
            p = put_u16(img, p, mid_delta);
            img[p++] = 0x0a; /* DW_CFA_remember_state */
            img[p++] = 0x0e; /* DW_CFA_def_cfa_offset 8 */
            p = put_uleb(img, p, 8);
            img[p++] = (uint8_t)(0xc0 | REG_RBP); /* DW_CFA_restore rbp */
            img[p++] = (uint8_t)(0x40 | 4);
            img[p++] = 0x0b; /* DW_CFA_restore_state */
        }
        while (((p - eh_off) & 3) != 0) img[p++] = 0x00;
        put_u32(img, fde_len_pos, (uint32_t)(p - fde_len_pos - 4));
    }
    p = put_u32(img, p, 0); /* zero terminator */
    int eh_size = p - eh_off;

    /* Write .eh_frame_hdr */
    int hdr_off = p;
    img[p++] = 1;
    img[p++] = 0x1b;
    img[p++] = 0x03;
    img[p++] = 0x3b;
    p = put_u32(img, p, (uint32_t)eh_off);
    p = put_u32(img, p, (uint32_t)FUNCS_PER_ROUND);
    for (int i = 0; i < FUNCS_PER_ROUND; i++) {
        p = put_u32(img, p, (uint32_t)(func_pc[i] - TEXT_VADDR));
        p = put_u32(img, p, (uint32_t)fde_offs[i]);
    }
    int hdr_size = p - hdr_off;

    /* Write .shstrtab */
    int shstr_off = p;
    for (int i = 0; i < shstr_len; i++) img[p++] = (uint8_t)shstr[i];
    while ((p & 7) != 0) img[p++] = 0;

    /* Write ELF64 section headers */
    int shoff = p;
    write_shdr(img, shoff + 0 * SHDR_SIZE, 0, 0, 0, 0, 0, 0);
    write_shdr(img, shoff + 1 * SHDR_SIZE, 1, 1, 6, TEXT_VADDR, text_off, text_size);
    write_shdr(img, shoff + 2 * SHDR_SIZE, 7, 1, 2, TEXT_VADDR + eh_off, eh_off, eh_size);
    write_shdr(img, shoff + 3 * SHDR_SIZE, 17, 1, 2, TEXT_VADDR + hdr_off, hdr_off, hdr_size);
    write_shdr(img, shoff + 4 * SHDR_SIZE, 31, 3, 0, 0, shstr_off, shstr_len);
    int total_size = shoff + N_SECTIONS * SHDR_SIZE;

    /* Write ELF64 file header */
    img[0] = 0x7f;
    img[1] = 'E';
    img[2] = 'L';
    img[3] = 'F';
    img[4] = 2;
    img[5] = 1;
    img[6] = 1;
    put_u16(img, 16, 2);
    put_u16(img, 18, 62);
    put_u32(img, 20, 1);
    put_u64(img, 24, TEXT_VADDR);
    put_u64(img, 40, (uint64_t)shoff);
    put_u16(img, 52, EH_HDR_SIZE);
    put_u16(img, 58, SHDR_SIZE);
    put_u16(img, 60, N_SECTIONS);
    put_u16(img, 62, 4);
    return total_size;
}

static int str_eq_at(const uint8_t *img, int off, const char *s) {
    int i = 0;
    while (s[i] != 0) {
        if (img[off + i] != (uint8_t)s[i]) return 0;
        i++;
    }
    return img[off + i] == 0;
}

static int parse_elf64(const uint8_t *img, int img_len, ElfInfo *info, Stats *st) {
    if (img_len < EH_HDR_SIZE || img[0] != 0x7f || img[1] != 'E' || img[2] != 'L' || img[3] != 'F') {
        return 0;
    }
    if (img[4] != 2 || img[5] != 1 || get_u16(img, 18) != 62) return 0;
    int shoff = (int)get_u32(img, 40);
    int shnum = (int)get_u16(img, 60);
    int shstrndx = (int)get_u16(img, 62);
    if (shoff + shnum * SHDR_SIZE > img_len || shstrndx >= shnum) return 0;
    int shstr_off = (int)get_u32(img, shoff + shstrndx * SHDR_SIZE + 24);
    info->text_off = 0;
    info->text_vaddr = 0;
    info->eh_off = 0;
    info->eh_size = 0;
    info->hdr_off = 0;
    info->hdr_size = 0;
    for (int i = 0; i < shnum; i++) {
        int s = shoff + i * SHDR_SIZE;
        int nm = shstr_off + (int)get_u32(img, s);
        int addr = (int)get_u32(img, s + 16);
        int off = (int)get_u32(img, s + 24);
        int sz = (int)get_u32(img, s + 32);
        st->sections += 1;
        if (str_eq_at(img, nm, ".text")) {
            info->text_off = off;
            info->text_vaddr = addr;
        } else if (str_eq_at(img, nm, ".eh_frame")) {
            info->eh_off = off;
            info->eh_size = sz;
        } else if (str_eq_at(img, nm, ".eh_frame_hdr")) {
            info->hdr_off = off;
            info->hdr_size = sz;
        }
    }
    info->fde_count = (int)get_u32(img, info->hdr_off + 8);
    info->cie_off = (int)get_u32(img, info->hdr_off + 4);

    /* Parse CIE header */
    int cie_len = (int)get_u32(img, info->cie_off);
    int cie_end = info->cie_off + 4 + cie_len;
    int p = info->cie_off + 9; /* skip len(4), id(4), version(1) */
    while (p < cie_end && img[p] != 0) p++;
    p++; /* skip NUL */
    p = read_uleb(img, p, cie_end, &info->cie_code_align);
    st->uleb_cnt += 1;
    p = read_sleb(img, p, cie_end, &info->cie_data_align);
    st->sleb_cnt += 1;
    p = read_uleb(img, p, cie_end, &info->cie_ra_reg);
    st->uleb_cnt += 1;
    int aug_len = 0;
    p = read_uleb(img, p, cie_end, &aug_len);
    st->uleb_cnt += 1;
    p += aug_len;
    info->cie_insns_off = p;
    info->cie_insns_end = cie_end;
    return 1;
}

static int find_fde_offset(const uint8_t *img, const ElfInfo *info, int query_pc) {
    int rel_pc = query_pc - info->text_vaddr;
    int lo = 0;
    int hi = info->fde_count - 1;
    int tbl = info->hdr_off + 12;
    int best = -1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        int entry_pc = (int)get_u32(img, tbl + mid * 8);
        if (entry_pc <= rel_pc) {
            best = mid;
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    if (best < 0) return -1;
    return (int)get_u32(img, tbl + best * 8 + 4);
}

static void cfa_state_init(CfaState *cs) {
    cs->cfa_reg = REG_RSP;
    cs->cfa_off = 0;
    cs->sp = 0;
    for (int r = 0; r < NUM_REGS; r++) {
        cs->rkind[r] = RULE_SAME;
        cs->rval[r] = 0;
    }
    cs->rkind[REG_RIP] = RULE_UNDEF;
}

static void exec_cfa_insns(
    const uint8_t *img, int start, int end, int code_align, int data_align, int pc_init,
    int target_pc, const CfaState *init_row, CfaState *cs, Stats *st
) {
    int p = start;
    int loc = pc_init;
    while (p < end && loc <= target_pc) {
        uint8_t op = img[p++];
        uint8_t hi2 = (uint8_t)(op & 0xc0u);
        st->cfa_ops += 1;
        if (hi2 == 0x40u) {
            loc += (int)(op & 0x3fu) * code_align;
        } else if (hi2 == 0x80u) {
            int reg = (int)(op & 0x3fu);
            int u = 0;
            p = read_uleb(img, p, end, &u);
            st->uleb_cnt += 1;
            if (reg < NUM_REGS) {
                cs->rkind[reg] = RULE_OFFSET;
                cs->rval[reg] = u * data_align;
            }
        } else if (hi2 == 0xc0u) {
            int reg = (int)(op & 0x3fu);
            if (reg < NUM_REGS) {
                cs->rkind[reg] = init_row->rkind[reg];
                cs->rval[reg] = init_row->rval[reg];
            }
        } else if (op == 0x00u) {
            /* DW_CFA_nop */
        } else if (op == 0x02u) {
            loc += (int)img[p++] * code_align;
        } else if (op == 0x03u) {
            loc += (int)get_u16(img, p) * code_align;
            p += 2;
        } else if (op == 0x05u) {
            int reg = 0, u = 0;
            p = read_uleb(img, p, end, &reg);
            p = read_uleb(img, p, end, &u);
            st->uleb_cnt += 2;
            if (reg < NUM_REGS) {
                cs->rkind[reg] = RULE_OFFSET;
                cs->rval[reg] = u * data_align;
            }
        } else if (op == 0x08u) {
            int reg = 0;
            p = read_uleb(img, p, end, &reg);
            st->uleb_cnt += 1;
            if (reg < NUM_REGS) {
                cs->rkind[reg] = RULE_SAME;
                cs->rval[reg] = 0;
            }
        } else if (op == 0x09u) {
            int r1 = 0, r2 = 0;
            p = read_uleb(img, p, end, &r1);
            p = read_uleb(img, p, end, &r2);
            st->uleb_cnt += 2;
            if (r1 < NUM_REGS && r2 < NUM_REGS) {
                cs->rkind[r1] = RULE_REG;
                cs->rval[r1] = r2;
            }
        } else if (op == 0x0au) {
            if (cs->sp < STATE_STACK_MAX) {
                int base = cs->sp * STATE_STRIDE;
                cs->stack[base] = cs->cfa_reg;
                cs->stack[base + 1] = cs->cfa_off;
                for (int r = 0; r < NUM_REGS; r++) {
                    cs->stack[base + 2 + r] = cs->rkind[r];
                    cs->stack[base + 2 + NUM_REGS + r] = cs->rval[r];
                }
                cs->sp += 1;
            }
        } else if (op == 0x0bu) {
            if (cs->sp > 0) {
                cs->sp -= 1;
                int base = cs->sp * STATE_STRIDE;
                cs->cfa_reg = cs->stack[base];
                cs->cfa_off = cs->stack[base + 1];
                for (int r = 0; r < NUM_REGS; r++) {
                    cs->rkind[r] = cs->stack[base + 2 + r];
                    cs->rval[r] = cs->stack[base + 2 + NUM_REGS + r];
                }
            }
        } else if (op == 0x0cu) {
            int reg = 0, off = 0;
            p = read_uleb(img, p, end, &reg);
            p = read_uleb(img, p, end, &off);
            st->uleb_cnt += 2;
            cs->cfa_reg = reg;
            cs->cfa_off = off;
        } else if (op == 0x0du) {
            int reg = 0;
            p = read_uleb(img, p, end, &reg);
            st->uleb_cnt += 1;
            cs->cfa_reg = reg;
        } else if (op == 0x0eu) {
            int off = 0;
            p = read_uleb(img, p, end, &off);
            st->uleb_cnt += 1;
            cs->cfa_off = off;
        } else if (op == 0x11u) {
            int reg = 0, sf = 0;
            p = read_uleb(img, p, end, &reg);
            p = read_sleb(img, p, end, &sf);
            st->uleb_cnt += 1;
            st->sleb_cnt += 1;
            if (reg < NUM_REGS) {
                cs->rkind[reg] = RULE_OFFSET;
                cs->rval[reg] = sf * data_align;
            }
        } else if (op == 0x13u) {
            int sf = 0;
            p = read_sleb(img, p, end, &sf);
            st->sleb_cnt += 1;
            cs->cfa_off = sf * data_align;
        }
    }
}

static int decode_fde_at_pc(
    const uint8_t *img, const ElfInfo *info, int fde_off, int query_pc, CfaState *out_cs, Stats *st
) {
    int fde_len = (int)get_u32(img, fde_off);
    int fde_end = fde_off + 4 + fde_len;
    int pc_begin = info->text_vaddr + (int)get_u32(img, fde_off + 8);
    int pc_range = (int)get_u32(img, fde_off + 12);
    if (query_pc < pc_begin || query_pc >= pc_begin + pc_range) return 0;
    int aug_len = 0;
    int insns_start = read_uleb(img, fde_off + 16, fde_end, &aug_len);
    st->uleb_cnt += 1;
    insns_start += aug_len;

    CfaState init_row;
    cfa_state_init(&init_row);
    exec_cfa_insns(
        img, info->cie_insns_off, info->cie_insns_end, info->cie_code_align, info->cie_data_align,
        pc_begin, pc_begin, &init_row, &init_row, st
    );
    *out_cs = init_row;
    exec_cfa_insns(
        img, insns_start, fde_end, info->cie_code_align, info->cie_data_align, pc_begin, query_pc,
        &init_row, out_cs, st
    );
    return 1;
}

static void run_round(uint8_t *img, int round_idx, Stats *st) {
    int func_pc[FUNCS_PER_ROUND];
    int func_len[FUNCS_PER_ROUND];
    int func_fsz[FUNCS_PER_ROUND];
    int func_fp[FUNCS_PER_ROUND];
    int func_mask[FUNCS_PER_ROUND];

    uint32_t seed = 0x9e3779b9u ^ (uint32_t)(round_idx * 2654435761u);
    int img_len = build_elf_image(img, seed, func_pc, func_len, func_fsz, func_fp, func_mask);
    st->elf_bytes += img_len;

    ElfInfo info;
    if (!parse_elf64(img, img_len, &info, st)) return;

    /* Pass 1: decode every FDE at mid-function PC to stress CFA bytecode decoder */
    for (int i = 0; i < FUNCS_PER_ROUND; i++) {
        int qpc = func_pc[i] + func_len[i] - 4;
        int fde_off = find_fde_offset(img, &info, qpc);
        CfaState cs;
        if (fde_off >= 0 && decode_fde_at_pc(img, &info, fde_off, qpc, &cs, st)) {
            st->fdes += 1;
            st->chk = fnv64_u32(st->chk, (uint32_t)(cs.cfa_reg * 1024 + cs.cfa_off));
        }
    }

    /* Pass 2: build and unwind synthetic multi-frame call stacks */
    int64_t stack_mem[STACK_WORDS];
    static const int callee_regs[5] = {REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15};
    uint32_t rng = xorshift32(seed ^ 0x55aa55aau);

    for (int u = 0; u < UNWINDS_PER_ROUND; u++) {
        for (int w = 0; w < STACK_WORDS; w++) stack_mem[w] = 0;
        rng = xorshift32(rng);
        int depth = 4 + (int)(rng & 7u);
        int64_t regs[NUM_REGS];
        for (int r = 0; r < NUM_REGS; r++) regs[r] = 0x1000 + r * 17 + u;
        regs[REG_RSP] = STACK_BASE + (STACK_WORDS - 4) * 8;
        regs[REG_RBP] = regs[REG_RSP];
        int cur_pc = ROOT_RIP;

        /* Push `depth` frames onto simulated stack */
        for (int d = 0; d < depth; d++) {
            rng = xorshift32(rng);
            int fi = (int)(rng & (FUNCS_PER_ROUND - 1));
            int64_t cfa = regs[REG_RSP];
            int cfa_idx = (int)((cfa - STACK_BASE) / 8);
            /* Save return address (cur_pc) at CFA - 8 */
            stack_mem[cfa_idx - 1] = cur_pc;
            int slot = 1;
            if (func_fp[fi]) {
                slot += 1;
                stack_mem[cfa_idx - slot] = regs[REG_RBP];
                regs[REG_RBP] = cfa - 16;
                regs[REG_RSP] = cfa - 16;
            } else {
                regs[REG_RSP] = cfa - 8 - func_fsz[fi];
            }
            for (int k = 0; k < 5; k++) {
                if (((func_mask[fi] >> k) & 1) != 0) {
                    slot += 1;
                    int r = callee_regs[k];
                    stack_mem[cfa_idx - slot] = regs[r];
                    regs[r] = (int64_t)(0x2000 + fi * 31 + d * 7 + k);
                }
            }
            cur_pc = func_pc[fi] + 16; /* inside body after prologue */
        }

        /* Unwind back to ROOT_RIP */
        st->unwinds += 1;
        for (int step = 0; step < 16 && cur_pc != ROOT_RIP; step++) {
            int fde_off = find_fde_offset(img, &info, cur_pc);
            if (fde_off < 0) break;
            CfaState cs;
            if (!decode_fde_at_pc(img, &info, fde_off, cur_pc, &cs, st)) break;
            int64_t cfa = regs[cs.cfa_reg] + cs.cfa_off;
            int64_t next_regs[NUM_REGS];
            for (int r = 0; r < NUM_REGS; r++) next_regs[r] = regs[r];
            for (int r = 0; r < NUM_REGS; r++) {
                if (cs.rkind[r] == RULE_OFFSET) {
                    int idx = (int)((cfa + cs.rval[r] - STACK_BASE) / 8);
                    if (idx >= 0 && idx < STACK_WORDS) {
                        next_regs[r] = stack_mem[idx];
                        st->regs_restored += 1;
                    }
                } else if (cs.rkind[r] == RULE_REG) {
                    next_regs[r] = regs[cs.rval[r]];
                    st->regs_restored += 1;
                }
            }
            next_regs[REG_RSP] = cfa;
            cur_pc = (int)next_regs[info.cie_ra_reg];
            for (int r = 0; r < NUM_REGS; r++) regs[r] = next_regs[r];
            st->frames += 1;
            st->chk = fnv64_u32(st->chk, (uint32_t)(cfa & 0xffffffffu));
            st->chk = fnv64_u32(st->chk, (uint32_t)(cur_pc & 0xffffffffu));
            st->chk = fnv64_u32(st->chk, (uint32_t)(regs[REG_RBP] & 0xffffffffu));
            st->chk = fnv64_u32(st->chk, (uint32_t)(regs[REG_RBX] & 0xffffffffu));
        }
    }
}

int main(int argc, char **argv) {
    int scale = DEFAULT_SCALE;
    if (argc > 1) {
        int v = atoi(argv[1]);
        if (v >= 1 && v <= MAX_SCALE) scale = v;
    }
    int rounds = scale * BASE_ROUNDS;
    uint8_t *img = (uint8_t *)malloc(IMG_CAP);
    if (!img) return 1;

    Stats st;
    st.elf_bytes = 0;
    st.sections = 0;
    st.fdes = 0;
    st.cfa_ops = 0;
    st.uleb_cnt = 0;
    st.sleb_cnt = 0;
    st.unwinds = 0;
    st.frames = 0;
    st.regs_restored = 0;
    st.chk.hi = 3421674724u;
    st.chk.lo = 2216829733u;

    for (int r = 0; r < rounds; r++) {
        run_round(img, r, &st);
    }
    free(img);

    printf(
        "sys_elf_dwarf_ehframe_sim scale=%d rounds=%d elf_bytes=%lld sections=%lld "
        "fdes=%lld cfa_ops=%lld uleb=%lld sleb=%lld unwinds=%lld frames=%lld "
        "regs_restored=%lld fnv64=%08x%08x\n",
        scale, rounds, (long long)st.elf_bytes, (long long)st.sections, (long long)st.fdes,
        (long long)st.cfa_ops, (long long)st.uleb_cnt, (long long)st.sleb_cnt,
        (long long)st.unwinds, (long long)st.frames, (long long)st.regs_restored,
        st.chk.hi, st.chk.lo
    );
    return 0;
}
