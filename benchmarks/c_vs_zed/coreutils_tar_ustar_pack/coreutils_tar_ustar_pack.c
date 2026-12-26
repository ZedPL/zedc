/*
 * POSIX.1-1988 `tar` ustar 512-Byte Header Formatter, Octal Checksum Verifier,
 * Archive Packer, and Round-Trip Extractor over Synthetic VFS Trees (C99).
 *
 * Bit-exact C99 counterpart to `coreutils_tar_ustar_pack.zed`.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    BASE_ARCHIVES = 256,
    ARCHIVE_CAP = 131072,
    PATH_CAP = 256,
    LINK_CAP = 128,
    BLOCK_SIZE = 512,
    TAR_NAME_OFF = 0,
    TAR_NAME_LEN = 100,
    TAR_MODE_OFF = 100,
    TAR_UID_OFF = 108,
    TAR_GID_OFF = 116,
    TAR_SIZE_OFF = 124,
    TAR_MTIME_OFF = 136,
    TAR_CHKSUM_OFF = 148,
    TAR_TYPE_OFF = 156,
    TAR_LINK_OFF = 157,
    TAR_LINK_LEN = 100,
    TAR_MAGIC_OFF = 257,
    TAR_VER_OFF = 263,
    TAR_UNAME_OFF = 265,
    TAR_GNAME_OFF = 297,
    TAR_DEVMAJ_OFF = 329,
    TAR_DEVMIN_OFF = 337,
    TAR_PREFIX_OFF = 345,
    TAR_PREFIX_LEN = 155,
    TYPE_REG = 48,
    TYPE_LNK = 49,
    TYPE_SYM = 50,
    TYPE_DIR = 53,
    M31 = 2147483647,
    LCG_MUL = 1103515245,
    LCG_INC = 12345,
    SEED_BASE = 314159265,
    SEED_STRIDE = 26544357,
    BASE_MTIME = 1700000000
};

static const uint64_t M32 = 4294967295ULL;
static const uint64_t FNV_INIT_HI = 3421674724ULL;
static const uint64_t FNV_INIT_LO = 2216829733ULL;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U64;

typedef struct {
    int64_t typeflag;
    int64_t mode;
    int64_t uid;
    int64_t gid;
    int64_t size;
    int64_t mtime;
    int64_t is_long;
    int64_t payload_seed;
    int64_t user_idx;
    int64_t group_idx;
} EntrySpec;

typedef struct {
    int64_t archives;
    int64_t entries;
    int64_t reg_files;
    int64_t dirs;
    int64_t links;
    int64_t long_paths;
    int64_t payload_bytes;
    int64_t archive_bytes;
    int64_t blocks;
    int64_t chksum_ok;
    int64_t verify_err;
    U64 h;
} BenchSummary;

static int64_t lcg_next(int64_t s) {
    return ((s & M31) * (int64_t)LCG_MUL + (int64_t)LCG_INC) & M31;
}

static U64 fnv_init(void) {
    U64 h;
    h.hi = FNV_INIT_HI;
    h.lo = FNV_INIT_LO;
    return h;
}

static U64 fnv_byte(U64 h, int64_t byte) {
    uint64_t x = h.lo ^ ((uint64_t)byte & 255ULL);
    uint64_t prod = x * 435ULL;
    uint64_t nh = (h.hi * 435ULL + (prod >> 32) + (x & 16777215ULL) * 256ULL) & M32;
    h.hi = nh;
    h.lo = prod & M32;
    return h;
}

static U64 fnv_buf(U64 h, const int64_t *buf, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        h = fnv_byte(h, buf[i]);
    }
    return h;
}

static U64 fnv_i64(U64 h, int64_t v) {
    uint64_t uv = (uint64_t)v;
    for (int k = 0; k < 8; ++k) {
        h = fnv_byte(h, (int64_t)((uv >> (k * 8)) & 255ULL));
    }
    return h;
}

static int64_t padded_size(int64_t sz) {
    return (sz + BLOCK_SIZE - 1) & ~(int64_t)(BLOCK_SIZE - 1);
}

static int64_t write_dec2(int64_t *buf, int64_t pos, int64_t v) {
    buf[pos] = 48 + ((v / 10) % 10);
    buf[pos + 1] = 48 + (v % 10);
    return pos + 2;
}

static int64_t write_dec3(int64_t *buf, int64_t pos, int64_t v) {
    buf[pos] = 48 + ((v / 100) % 10);
    buf[pos + 1] = 48 + ((v / 10) % 10);
    buf[pos + 2] = 48 + (v % 10);
    return pos + 3;
}

static void write_octal(int64_t *buf, int64_t off, int64_t digits, int64_t val) {
    for (int64_t i = 0; i < digits; ++i) {
        int64_t shift = (digits - 1 - i) * 3;
        buf[off + i] = 48 + ((val >> shift) & 7);
    }
    buf[off + digits] = 0;
}

static int64_t parse_octal(const int64_t *buf, int64_t off, int64_t max_len) {
    int64_t i = 0;
    while (i < max_len && buf[off + i] == 32) {
        i += 1;
    }
    int64_t acc = 0;
    int64_t seen = 0;
    int64_t bad = 0;
    while (i < max_len && buf[off + i] != 0 && buf[off + i] != 32) {
        int64_t ch = buf[off + i];
        if (ch >= 48 && ch <= 55) {
            acc = (acc << 3) | (ch - 48);
            seen = 1;
        } else {
            bad = 1;
        }
        i += 1;
    }
    return (bad == 0 && seen == 1) ? acc : -1;
}

static int64_t header_checksum(const int64_t *buf, int64_t hdr_off) {
    int64_t sum = 0;
    for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
        int64_t b = (i >= TAR_CHKSUM_OFF && i < TAR_CHKSUM_OFF + 8) ? 32 : (buf[hdr_off + i] & 255);
        sum += b;
    }
    return sum;
}

static int64_t user_uid_by_idx(int64_t idx) {
    if (idx == 0) {
        return 0;
    }
    if (idx == 1) {
        return 1000;
    }
    if (idx == 2) {
        return 1001;
    }
    return 65534;
}

static int64_t group_gid_by_idx(int64_t idx) {
    if (idx == 0) {
        return 0;
    }
    if (idx == 1) {
        return 100;
    }
    if (idx == 2) {
        return 1000;
    }
    return 65534;
}

static void write_ugname(int64_t *buf, int64_t off, int64_t idx, int64_t is_group) {
    if (is_group == 0) {
        if (idx == 0) {
            buf[off] = 114;
            buf[off + 1] = 111;
            buf[off + 2] = 111;
            buf[off + 3] = 116;
        } else if (idx == 1) {
            buf[off] = 98;
            buf[off + 1] = 117;
            buf[off + 2] = 105;
            buf[off + 3] = 108;
            buf[off + 4] = 100;
            buf[off + 5] = 101;
            buf[off + 6] = 114;
        } else if (idx == 2) {
            buf[off] = 122;
            buf[off + 1] = 101;
            buf[off + 2] = 100;
            buf[off + 3] = 100;
            buf[off + 4] = 101;
            buf[off + 5] = 118;
        } else {
            buf[off] = 110;
            buf[off + 1] = 111;
            buf[off + 2] = 98;
            buf[off + 3] = 111;
            buf[off + 4] = 100;
            buf[off + 5] = 121;
        }
    } else {
        if (idx == 0) {
            buf[off] = 114;
            buf[off + 1] = 111;
            buf[off + 2] = 111;
            buf[off + 3] = 116;
        } else if (idx == 1) {
            buf[off] = 115;
            buf[off + 1] = 116;
            buf[off + 2] = 97;
            buf[off + 3] = 102;
            buf[off + 4] = 102;
        } else if (idx == 2) {
            buf[off] = 119;
            buf[off + 1] = 104;
            buf[off + 2] = 101;
            buf[off + 3] = 101;
            buf[off + 4] = 108;
        } else {
            buf[off] = 110;
            buf[off + 1] = 111;
            buf[off + 2] = 103;
            buf[off + 3] = 114;
            buf[off + 4] = 111;
            buf[off + 5] = 117;
            buf[off + 6] = 112;
        }
    }
}

static EntrySpec gen_entry_spec(int64_t arch_idx, int64_t entry_idx) {
    int64_t s1 = lcg_next((SEED_BASE + arch_idx * SEED_STRIDE + entry_idx * 104729) & M31);
    int64_t s2 = lcg_next(s1);
    int64_t s3 = lcg_next(s2);
    int64_t kind = (s1 >> 10) % 10;

    EntrySpec sp;
    if (entry_idx == 0 || kind < 2) {
        sp.typeflag = TYPE_DIR;
        sp.mode = 493;
        sp.size = 0;
    } else if (kind == 2) {
        sp.typeflag = TYPE_SYM;
        sp.mode = 511;
        sp.size = 0;
    } else if (kind == 3) {
        sp.typeflag = TYPE_LNK;
        sp.mode = 420;
        sp.size = 0;
    } else {
        sp.typeflag = TYPE_REG;
        sp.mode = ((s2 >> 8) & 3) == 0 ? 493 : 420;
        int64_t sz_pick = (s2 >> 12) & 15;
        if (sz_pick == 0) {
            sp.size = 0;
        } else if (sz_pick == 1) {
            sp.size = 1;
        } else if (sz_pick == 2) {
            sp.size = 511;
        } else if (sz_pick == 3) {
            sp.size = 512;
        } else if (sz_pick == 4) {
            sp.size = 513;
        } else if (sz_pick == 5) {
            sp.size = 1024;
        } else {
            sp.size = 64 + ((s3 >> 10) % 2400);
        }
    }
    sp.user_idx = (s1 >> 16) & 3;
    sp.group_idx = (s1 >> 18) & 3;
    sp.uid = user_uid_by_idx(sp.user_idx);
    sp.gid = group_gid_by_idx(sp.group_idx);
    sp.mtime = BASE_MTIME + arch_idx * 3600 + entry_idx * 61 + ((s2 >> 16) & 4095);
    sp.is_long = ((s3 >> 8) & 3) == 0 ? 1 : 0;
    sp.payload_seed = lcg_next(s3);
    return sp;
}

static int64_t gen_entry_path(int64_t *buf, int64_t arch_idx, int64_t entry_idx, int64_t is_dir, int64_t is_long) {
    int64_t pos = 0;
    if (is_long == 1) {
        for (int64_t d = 0; d < 8; ++d) {
            buf[pos] = 115;
            buf[pos + 1] = 101;
            buf[pos + 2] = 103;
            buf[pos + 3] = 95;
            pos = write_dec2(buf, pos + 4, (arch_idx + d) % 100);
            buf[pos] = 95;
            buf[pos + 1] = 108;
            buf[pos + 2] = 97;
            buf[pos + 3] = 121;
            buf[pos + 4] = 101;
            buf[pos + 5] = 114;
            buf[pos + 6] = 48 + (d % 10);
            buf[pos + 7] = 47;
            pos += 8;
        }
    } else {
        buf[pos] = 112;
        buf[pos + 1] = 107;
        buf[pos + 2] = 103;
        buf[pos + 3] = 95;
        pos = write_dec2(buf, pos + 4, arch_idx % 100);
        buf[pos] = 47;
        buf[pos + 1] = 100;
        pos = write_dec2(buf, pos + 2, (entry_idx / 4) % 100);
        buf[pos] = 47;
        pos += 1;
    }
    buf[pos] = 101;
    buf[pos + 1] = 110;
    buf[pos + 2] = 116;
    buf[pos + 3] = 95;
    pos = write_dec3(buf, pos + 4, entry_idx);
    if (is_dir == 1) {
        buf[pos] = 47;
        pos += 1;
    } else {
        buf[pos] = 46;
        buf[pos + 1] = 100;
        buf[pos + 2] = 97;
        buf[pos + 3] = 116;
        pos += 4;
    }
    return pos;
}

static int64_t gen_link_target(int64_t *buf, int64_t arch_idx, int64_t entry_idx) {
    int64_t pos = 0;
    buf[pos] = 112;
    buf[pos + 1] = 107;
    buf[pos + 2] = 103;
    buf[pos + 3] = 95;
    pos = write_dec2(buf, pos + 4, arch_idx % 100);
    buf[pos] = 47;
    buf[pos + 1] = 116;
    buf[pos + 2] = 103;
    buf[pos + 3] = 116;
    buf[pos + 4] = 95;
    pos = write_dec3(buf, pos + 5, entry_idx % 16);
    buf[pos] = 46;
    buf[pos + 1] = 98;
    buf[pos + 2] = 105;
    buf[pos + 3] = 110;
    return pos + 4;
}

static int64_t find_ustar_split(const int64_t *path, int64_t path_len) {
    int64_t best = -1;
    for (int64_t k = 1; k < path_len - 1; ++k) {
        if (path[k] == 47 && k <= TAR_PREFIX_LEN && path_len - 1 - k <= TAR_NAME_LEN) {
            best = k;
        }
    }
    return best;
}

static int64_t pack_entry(
    int64_t *arch,
    int64_t hdr_off,
    const EntrySpec *sp,
    const int64_t *path,
    int64_t path_len,
    const int64_t *link,
    int64_t link_len,
    int64_t *used_prefix_out
) {
    for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
        arch[hdr_off + i] = 0;
    }
    int64_t used_prefix = 0;
    if (path_len <= TAR_NAME_LEN) {
        for (int64_t i = 0; i < path_len; ++i) {
            arch[hdr_off + TAR_NAME_OFF + i] = path[i];
        }
    } else {
        int64_t split = find_ustar_split(path, path_len);
        used_prefix = 1;
        for (int64_t i = 0; i < split; ++i) {
            arch[hdr_off + TAR_PREFIX_OFF + i] = path[i];
        }
        int64_t nlen = path_len - 1 - split;
        for (int64_t i = 0; i < nlen; ++i) {
            arch[hdr_off + TAR_NAME_OFF + i] = path[split + 1 + i];
        }
    }
    *used_prefix_out = used_prefix;

    write_octal(arch, hdr_off + TAR_MODE_OFF, 7, sp->mode);
    write_octal(arch, hdr_off + TAR_UID_OFF, 7, sp->uid);
    write_octal(arch, hdr_off + TAR_GID_OFF, 7, sp->gid);
    write_octal(arch, hdr_off + TAR_SIZE_OFF, 11, sp->size);
    write_octal(arch, hdr_off + TAR_MTIME_OFF, 11, sp->mtime);
    for (int64_t i = 0; i < 8; ++i) {
        arch[hdr_off + TAR_CHKSUM_OFF + i] = 32;
    }
    arch[hdr_off + TAR_TYPE_OFF] = sp->typeflag;
    for (int64_t i = 0; i < link_len; ++i) {
        arch[hdr_off + TAR_LINK_OFF + i] = link[i];
    }
    arch[hdr_off + TAR_MAGIC_OFF] = 117;
    arch[hdr_off + TAR_MAGIC_OFF + 1] = 115;
    arch[hdr_off + TAR_MAGIC_OFF + 2] = 116;
    arch[hdr_off + TAR_MAGIC_OFF + 3] = 97;
    arch[hdr_off + TAR_MAGIC_OFF + 4] = 114;
    arch[hdr_off + TAR_MAGIC_OFF + 5] = 0;
    arch[hdr_off + TAR_VER_OFF] = 48;
    arch[hdr_off + TAR_VER_OFF + 1] = 48;
    write_ugname(arch, hdr_off + TAR_UNAME_OFF, sp->user_idx, 0);
    write_ugname(arch, hdr_off + TAR_GNAME_OFF, sp->group_idx, 1);
    write_octal(arch, hdr_off + TAR_DEVMAJ_OFF, 7, 0);
    write_octal(arch, hdr_off + TAR_DEVMIN_OFF, 7, 0);

    int64_t cksum = header_checksum(arch, hdr_off);
    write_octal(arch, hdr_off + TAR_CHKSUM_OFF, 6, cksum);
    arch[hdr_off + TAR_CHKSUM_OFF + 7] = 32;

    int64_t data_off = hdr_off + BLOCK_SIZE;
    if (sp->typeflag == TYPE_REG && sp->size > 0) {
        int64_t s = sp->payload_seed;
        for (int64_t i = 0; i < sp->size; ++i) {
            s = lcg_next(s);
            arch[data_off + i] = (s >> 16) & 255;
        }
        int64_t pad = (BLOCK_SIZE - (sp->size & 511)) & 511;
        for (int64_t i = 0; i < pad; ++i) {
            arch[data_off + sp->size + i] = 0;
        }
        return data_off + sp->size + pad;
    }
    return data_off;
}

static int64_t is_zero_block(const int64_t *arch, int64_t off) {
    for (int64_t i = 0; i < BLOCK_SIZE; ++i) {
        if (arch[off + i] != 0) {
            return 0;
        }
    }
    return 1;
}

static int64_t cstr_len(const int64_t *arch, int64_t off, int64_t max_len) {
    int64_t n = 0;
    while (n < max_len && arch[off + n] != 0) {
        n += 1;
    }
    return n;
}

static int64_t verify_reconstructed_path(
    const int64_t *arch,
    int64_t hdr_off,
    const int64_t *exp_path,
    int64_t exp_len
) {
    int64_t plen = cstr_len(arch, hdr_off + TAR_PREFIX_OFF, TAR_PREFIX_LEN);
    int64_t nlen = cstr_len(arch, hdr_off + TAR_NAME_OFF, TAR_NAME_LEN);
    int64_t total = plen > 0 ? (plen + 1 + nlen) : nlen;
    if (total != exp_len) {
        return 1;
    }
    int64_t err = 0;
    if (plen > 0) {
        for (int64_t i = 0; i < plen; ++i) {
            if (arch[hdr_off + TAR_PREFIX_OFF + i] != exp_path[i]) {
                err += 1;
            }
        }
        if (exp_path[plen] != 47) {
            err += 1;
        }
        for (int64_t i = 0; i < nlen; ++i) {
            if (arch[hdr_off + TAR_NAME_OFF + i] != exp_path[plen + 1 + i]) {
                err += 1;
            }
        }
    } else {
        for (int64_t i = 0; i < nlen; ++i) {
            if (arch[hdr_off + TAR_NAME_OFF + i] != exp_path[i]) {
                err += 1;
            }
        }
    }
    return err;
}

static void run_archive(
    int64_t arch_idx,
    int64_t *arch_buf,
    int64_t *path_buf,
    int64_t *link_buf,
    BenchSummary *sum
) {
    int64_t n_entries = 24 + (arch_idx % 9);
    int64_t pos = 0;
    int64_t long_cnt = 0;
    int64_t reg_cnt = 0;
    int64_t dir_cnt = 0;
    int64_t lnk_cnt = 0;
    int64_t pay_bytes = 0;

    for (int64_t e = 0; e < n_entries; ++e) {
        EntrySpec sp = gen_entry_spec(arch_idx, e);
        int64_t is_dir = sp.typeflag == TYPE_DIR ? 1 : 0;
        int64_t path_len = gen_entry_path(path_buf, arch_idx, e, is_dir, sp.is_long);
        int64_t link_len =
            (sp.typeflag == TYPE_SYM || sp.typeflag == TYPE_LNK) ? gen_link_target(link_buf, arch_idx, e) : 0;
        int64_t used_prefix = 0;
        pos = pack_entry(arch_buf, pos, &sp, path_buf, path_len, link_buf, link_len, &used_prefix);
        long_cnt += used_prefix;
        if (sp.typeflag == TYPE_REG) {
            reg_cnt += 1;
            pay_bytes += sp.size;
        } else if (sp.typeflag == TYPE_DIR) {
            dir_cnt += 1;
        } else {
            lnk_cnt += 1;
        }
    }

    for (int64_t i = 0; i < BLOCK_SIZE * 2; ++i) {
        arch_buf[pos + i] = 0;
    }
    int64_t arch_len = pos + BLOCK_SIZE * 2;
    U64 h = fnv_buf(sum->h, arch_buf, arch_len);

    int64_t rpos = 0;
    int64_t ext_idx = 0;
    int64_t cksum_ok = 0;
    int64_t verr = 0;
    while (rpos + BLOCK_SIZE <= arch_len) {
        if (is_zero_block(arch_buf, rpos) == 1) {
            if (rpos + BLOCK_SIZE < arch_len && is_zero_block(arch_buf, rpos + BLOCK_SIZE) == 1) {
                rpos += BLOCK_SIZE * 2;
                break;
            }
            verr += 1;
            break;
        }
        EntrySpec sp = gen_entry_spec(arch_idx, ext_idx);
        int64_t is_dir = sp.typeflag == TYPE_DIR ? 1 : 0;
        int64_t path_len = gen_entry_path(path_buf, arch_idx, ext_idx, is_dir, sp.is_long);
        int64_t link_len = (sp.typeflag == TYPE_SYM || sp.typeflag == TYPE_LNK)
                               ? gen_link_target(link_buf, arch_idx, ext_idx)
                               : 0;

        int64_t magic_ok = (arch_buf[rpos + TAR_MAGIC_OFF] == 117 && arch_buf[rpos + TAR_MAGIC_OFF + 1] == 115 &&
                            arch_buf[rpos + TAR_MAGIC_OFF + 2] == 116 && arch_buf[rpos + TAR_MAGIC_OFF + 3] == 97 &&
                            arch_buf[rpos + TAR_MAGIC_OFF + 4] == 114 && arch_buf[rpos + TAR_MAGIC_OFF + 5] == 0 &&
                            arch_buf[rpos + TAR_VER_OFF] == 48 && arch_buf[rpos + TAR_VER_OFF + 1] == 48)
                               ? 1
                               : 0;
        int64_t got_ck = parse_octal(arch_buf, rpos + TAR_CHKSUM_OFF, 8);
        int64_t exp_ck = header_checksum(arch_buf, rpos);
        if (got_ck == exp_ck && magic_ok == 1) {
            cksum_ok += 1;
        } else {
            verr += 1;
        }

        int64_t got_mode = parse_octal(arch_buf, rpos + TAR_MODE_OFF, 8);
        int64_t got_uid = parse_octal(arch_buf, rpos + TAR_UID_OFF, 8);
        int64_t got_gid = parse_octal(arch_buf, rpos + TAR_GID_OFF, 8);
        int64_t got_size = parse_octal(arch_buf, rpos + TAR_SIZE_OFF, 12);
        int64_t got_mtime = parse_octal(arch_buf, rpos + TAR_MTIME_OFF, 12);
        int64_t got_type = arch_buf[rpos + TAR_TYPE_OFF];
        if (got_mode != sp.mode || got_uid != sp.uid || got_gid != sp.gid || got_size != sp.size ||
            got_mtime != sp.mtime || got_type != sp.typeflag) {
            verr += 1;
        }
        verr += verify_reconstructed_path(arch_buf, rpos, path_buf, path_len);

        int64_t got_llen = cstr_len(arch_buf, rpos + TAR_LINK_OFF, TAR_LINK_LEN);
        if (got_llen != link_len) {
            verr += 1;
        } else {
            for (int64_t i = 0; i < link_len; ++i) {
                if (arch_buf[rpos + TAR_LINK_OFF + i] != link_buf[i]) {
                    verr += 1;
                }
            }
        }

        int64_t data_off = rpos + BLOCK_SIZE;
        if (got_type == TYPE_REG && got_size > 0) {
            int64_t s = sp.payload_seed;
            for (int64_t i = 0; i < got_size; ++i) {
                s = lcg_next(s);
                int64_t b = arch_buf[data_off + i];
                if (b != ((s >> 16) & 255)) {
                    verr += 1;
                }
                h = fnv_byte(h, b);
            }
            int64_t pad = (BLOCK_SIZE - (got_size & 511)) & 511;
            for (int64_t i = 0; i < pad; ++i) {
                if (arch_buf[data_off + got_size + i] != 0) {
                    verr += 1;
                }
            }
            rpos = data_off + padded_size(got_size);
        } else {
            rpos = data_off;
        }
        ext_idx += 1;
    }

    if (ext_idx != n_entries || rpos != arch_len) {
        verr += 1;
    }

    sum->archives += 1;
    sum->entries += n_entries;
    sum->reg_files += reg_cnt;
    sum->dirs += dir_cnt;
    sum->links += lnk_cnt;
    sum->long_paths += long_cnt;
    sum->payload_bytes += pay_bytes;
    sum->archive_bytes += arch_len;
    sum->blocks += arch_len / BLOCK_SIZE;
    sum->chksum_ok += cksum_ok;
    sum->verify_err += verr;
    sum->h = h;
}

static int64_t parse_pos_int(const char *s) {
    if (s == NULL || s[0] == '\0') {
        return 0;
    }
    int64_t acc = 0;
    for (size_t i = 0; s[i] != '\0'; ++i) {
        if (s[i] < '0' || s[i] > '9') {
            return 0;
        }
        if (acc > 1000000) {
            return 0;
        }
        acc = acc * 10 + (int64_t)(s[i] - '0');
    }
    return (acc > 0 && acc <= 1000000) ? acc : 0;
}

static int64_t parse_scale(int argc, char **argv) {
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int64_t v = parse_pos_int(argv[i + 1]);
            return v > 0 ? v : 1;
        }
    }
    if (argc > 1) {
        int64_t v = parse_pos_int(argv[1]);
        if (v > 0) {
            return v;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    int64_t scale = parse_scale(argc, argv);
    int64_t total_archives = (int64_t)BASE_ARCHIVES * scale;

    int64_t *arch_buf = (int64_t *)calloc((size_t)ARCHIVE_CAP, sizeof(int64_t));
    int64_t *path_buf = (int64_t *)calloc((size_t)PATH_CAP, sizeof(int64_t));
    int64_t *link_buf = (int64_t *)calloc((size_t)LINK_CAP, sizeof(int64_t));
    if (arch_buf == NULL || path_buf == NULL || link_buf == NULL) {
        free(arch_buf);
        free(path_buf);
        free(link_buf);
        return 2;
    }

    BenchSummary sum;
    memset(&sum, 0, sizeof(sum));
    sum.h = fnv_init();

    for (int64_t a = 0; a < total_archives; ++a) {
        run_archive(a, arch_buf, path_buf, link_buf, &sum);
    }

    U64 hf = sum.h;
    hf = fnv_i64(hf, sum.archives);
    hf = fnv_i64(hf, sum.entries);
    hf = fnv_i64(hf, sum.reg_files);
    hf = fnv_i64(hf, sum.dirs);
    hf = fnv_i64(hf, sum.links);
    hf = fnv_i64(hf, sum.long_paths);
    hf = fnv_i64(hf, sum.payload_bytes);
    hf = fnv_i64(hf, sum.archive_bytes);
    hf = fnv_i64(hf, sum.blocks);
    hf = fnv_i64(hf, sum.chksum_ok);

    int64_t ok = (sum.verify_err == 0 && sum.archives == total_archives && sum.chksum_ok == sum.entries &&
                  sum.reg_files > 0 && sum.dirs > 0 && sum.links > 0 && sum.long_paths > 0)
                     ? 1
                     : 0;

    printf(
        "coreutils_tar_ustar_pack scale=%" PRId64 " archives=%" PRId64 " entries=%" PRId64 " reg=%" PRId64
        " dirs=%" PRId64 " links=%" PRId64 " long_paths=%" PRId64 " payload_bytes=%" PRId64
        " archive_bytes=%" PRId64 " blocks=%" PRId64 " chksum_ok=%" PRId64 " verify_err=%" PRId64
        " ok=%" PRId64 " checksum=%08" PRIx32 "%08" PRIx32 "\n",
        scale,
        sum.archives,
        sum.entries,
        sum.reg_files,
        sum.dirs,
        sum.links,
        sum.long_paths,
        sum.payload_bytes,
        sum.archive_bytes,
        sum.blocks,
        sum.chksum_ok,
        sum.verify_err,
        ok,
        (uint32_t)hf.hi,
        (uint32_t)hf.lo
    );

    free(arch_buf);
    free(path_buf);
    free(link_buf);
    return ok ? 0 : 1;
}
