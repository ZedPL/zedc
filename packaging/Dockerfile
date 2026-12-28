# Multi-arch OCI image (linux/amd64, linux/arm64) for ghcr.io/zedpl/zedpl
# Expects pre-verified release binaries, pure-Zed runtime, and orthogonal backend dynlibs under:
#   dist/oci/<TARGETARCH>/{zedc,zedc-cross,zedi,zedsh,lib/zed/rt/{libzed_rt_pure.a,zed_start.o},lib/zed/backends/libzed_*}
FROM debian:bookworm-slim

ARG TARGETARCH
ARG ZED_VERSION

LABEL org.opencontainers.image.title="ZedPL Toolchain" \
      org.opencontainers.image.description="Zed compiler (zedc, zedc-cross), interpreter/JIT (zedi), and shell (zedsh)" \
      org.opencontainers.image.url="https://zedpl.org/" \
      org.opencontainers.image.source="https://github.com/ZedPL/zedc" \
      org.opencontainers.image.version="${ZED_VERSION}" \
      org.opencontainers.image.licenses="MIT"

RUN test -n "${ZED_VERSION}" || { echo "ERROR: ZED_VERSION build-arg must be set" >&2; exit 1; } \
    && apt-get update && apt-get install -y --no-install-recommends ca-certificates gcc libc6-dev lld && rm -rf /var/lib/apt/lists/*

COPY dist/oci/${TARGETARCH}/zedc /usr/local/bin/zedc
COPY dist/oci/${TARGETARCH}/zedc-cross /usr/local/bin/zedc-cross
COPY dist/oci/${TARGETARCH}/zedi /usr/local/bin/zedi
COPY dist/oci/${TARGETARCH}/zedsh /usr/local/bin/zedsh
COPY dist/oci/${TARGETARCH}/lib/zed/ /usr/local/lib/zed/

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
    && if [ -f /etc/shells ] && ! grep -qx '/usr/local/bin/zedsh' /etc/shells; then \
         if [ -s /etc/shells ] && [ "$(tail -c 1 /etc/shells | wc -l)" -eq 0 ]; then \
           printf '\n' >> /etc/shells; \
         fi; \
         printf '/usr/local/bin/zedsh\n' >> /etc/shells; \
       fi

ENTRYPOINT ["/usr/local/bin/zedc"]
CMD ["--help"]
