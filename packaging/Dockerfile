# Multi-arch OCI image (linux/amd64, linux/arm64) for ghcr.io/zedpl/zedpl
# Expects pre-verified release binaries, pure-Zed runtime, orthogonal backend dynlibs,
# and 3-tier libzed under:
#   dist/oci/<TARGETARCH>/{zedc,zedc-cross,zedi,zedsh,lib/zed/rt/{libzed_rt_pure.a,zed_start.o},lib/zed/backends/libzed_*,lib/libzed/{src,zir,libzed.so,.zed_meta}}
FROM debian:bookworm-slim

ARG TARGETARCH
ARG ZED_VERSION
ARG SOURCE_DATE_EPOCH=1767225600

LABEL org.opencontainers.image.title="ZedPL Toolchain" \
      org.opencontainers.image.description="Zed compiler (zedc, zedc-cross), interpreter/JIT (zedi), and shell (zedsh)" \
      org.opencontainers.image.url="https://zedpl.org/" \
      org.opencontainers.image.source="https://github.com/ZedPL/zedc" \
      org.opencontainers.image.version="${ZED_VERSION}" \
      org.opencontainers.image.licenses="MIT"

RUN test -n "${ZED_VERSION}" || { echo "ERROR: ZED_VERSION build-arg must be set" >&2; exit 1; } \
    && apt-get update && apt-get install -y --no-install-recommends ca-certificates lld && rm -rf /var/lib/apt/lists/*

COPY dist/oci/${TARGETARCH}/zedc /usr/local/bin/zedc
COPY dist/oci/${TARGETARCH}/zedc-cross /usr/local/bin/zedc-cross
COPY dist/oci/${TARGETARCH}/zedi /usr/local/bin/zedi
COPY dist/oci/${TARGETARCH}/zedsh /usr/local/bin/zedsh
COPY dist/oci/${TARGETARCH}/lib/zed/ /usr/local/lib/zed/
COPY dist/oci/${TARGETARCH}/lib/libzed/ /usr/local/lib/libzed/

RUN mkdir -p /usr/local/lib/zed/rt /usr/local/lib/zed/backends \
    && for bad in lib lib64; do \
         test ! -e "/usr/local/bin/${bad}" && test ! -L "/usr/local/bin/${bad}" \
           || { echo "ERROR: forbidden nested ${bad} directory inside /usr/local/bin" >&2; exit 1; }; \
       done \
    && for b in zedc zedc-cross zedi zedsh; do \
         test -f "/usr/local/bin/${b}" && test ! -L "/usr/local/bin/${b}" && test -s "/usr/local/bin/${b}" \
           || { echo "ERROR: missing or non-standalone /usr/local/bin/${b}" >&2; exit 1; }; \
       done \
    && chmod 0755 /usr/local/bin/zedc /usr/local/bin/zedc-cross /usr/local/bin/zedi /usr/local/bin/zedsh \
    && test -s /usr/local/lib/zed/rt/libzed_rt_pure.a \
    && test -s /usr/local/lib/zed/rt/zed_start.o \
    && chmod 0644 /usr/local/lib/zed/rt/libzed_rt_pure.a /usr/local/lib/zed/rt/zed_start.o \
    && for stem in \
         libzed_be_x64 libzed_be_arm64 libzed_be_riscv64 libzed_be_wasm \
         libzed_be_kintex7 libzed_be_ptx libzed_be_spirv libzed_be_mcu \
         libzed_os_linux libzed_os_macos libzed_os_windows libzed_os_wasi; do \
         test -s "/usr/local/lib/zed/backends/${stem}.so" \
           || { echo "ERROR: missing /usr/local/lib/zed/backends/${stem}.so" >&2; exit 1; }; \
         chmod 0755 "/usr/local/lib/zed/backends/${stem}.so"; \
       done \
    && test -d /usr/local/lib/libzed && test ! -L /usr/local/lib/libzed \
    && test -z "$(find /usr/local/lib/libzed -type l 2>/dev/null | head -n 1)" \
    && test -s /usr/local/lib/libzed/.zed_meta \
    && test -s /usr/local/lib/libzed/libzed.so \
    && test -d /usr/local/lib/libzed/zir \
    && grep -Fxq 'schema_version=libzed.meta/v1' /usr/local/lib/libzed/.zed_meta \
    && grep -Fxq 'tier3_lib=libzed.so' /usr/local/lib/libzed/.zed_meta \
    && LZ_T2="${SOURCE_DATE_EPOCH:-1767225600}" \
    && LZ_T1=$((LZ_T2 - 60)) \
    && LZ_T0=$((LZ_T2 - 120)) \
    && if grep -Fxq 'tier_mode=zero-source' /usr/local/lib/libzed/.zed_meta; then \
         test ! -e /usr/local/lib/libzed/src && LZ_T0=0; \
       else \
         test -d /usr/local/lib/libzed/src; \
       fi \
    && awk -v t0="$LZ_T0" -v t1="$LZ_T1" -v t2="$LZ_T2" ' \
         /^mtime_src_epoch=/  { print "mtime_src_epoch=" t0; next } \
         /^mtime_zir_epoch=/  { print "mtime_zir_epoch=" t1; next } \
         /^mtime_lib_epoch=/  { print "mtime_lib_epoch=" t2; next } \
         /^mtime_meta_epoch=/ { print "mtime_meta_epoch=" t2; next } \
         { print } \
       ' /usr/local/lib/libzed/.zed_meta > /usr/local/lib/libzed/.zed_meta.tmp \
    && mv -f /usr/local/lib/libzed/.zed_meta.tmp /usr/local/lib/libzed/.zed_meta \
    && chmod 0644 /usr/local/lib/libzed/.zed_meta \
    && chmod 0755 /usr/local/lib/libzed/libzed.so \
    && if [ -d /usr/local/lib/libzed/src ]; then \
         find /usr/local/lib/libzed/src -type f -exec touch -d "@${LZ_T0}" {} +; \
       fi \
    && find /usr/local/lib/libzed/zir -type f -exec touch -d "@${LZ_T1}" {} + \
    && touch -d "@${LZ_T2}" /usr/local/lib/libzed/libzed.so /usr/local/lib/libzed/.zed_meta \
    && LZ_MAX_SRC="$(find /usr/local/lib/libzed -path '/usr/local/lib/libzed/src/*' -type f -name '*.zed' -exec stat -c '%Y' {} + | sort -n | tail -n 1)" \
    && LZ_MIN_ZIR="$(find /usr/local/lib/libzed/zir -type f -name '*.zir' -exec stat -c '%Y' {} + | sort -n | head -n 1)" \
    && LZ_MAX_ZIR="$(find /usr/local/lib/libzed/zir -type f -name '*.zir' -exec stat -c '%Y' {} + | sort -n | tail -n 1)" \
    && LZ_LIB_M="$(stat -c '%Y' /usr/local/lib/libzed/libzed.so)" \
    && LZ_META_M="$(stat -c '%Y' /usr/local/lib/libzed/.zed_meta)" \
    && test -n "$LZ_MIN_ZIR" && test -n "$LZ_MAX_ZIR" \
    && { [ -z "$LZ_MAX_SRC" ] || [ "$LZ_MAX_SRC" -lt "$LZ_MIN_ZIR" ]; } \
    && test "$LZ_MIN_ZIR" -le "$LZ_MAX_ZIR" \
    && test "$LZ_MAX_ZIR" -lt "$LZ_LIB_M" \
    && test "$LZ_MAX_ZIR" -lt "$LZ_META_M" \
    && test "$LZ_LIB_M" -le "$LZ_T2" && test "$LZ_META_M" -le "$LZ_T2" \
    && if [ -f /etc/shells ] && ! grep -qx '/usr/local/bin/zedsh' /etc/shells; then \
         if [ -s /etc/shells ] && [ "$(tail -c 1 /etc/shells | wc -l)" -eq 0 ]; then \
           printf '\n' >> /etc/shells; \
         fi; \
         printf '/usr/local/bin/zedsh\n' >> /etc/shells; \
       fi

ENTRYPOINT ["/usr/local/bin/zedc"]
CMD ["--help"]
