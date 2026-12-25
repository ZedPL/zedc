# Multi-arch OCI image (linux/amd64, linux/arm64) for ghcr.io/zedpl/zedpl
# Expects pre-verified release binaries extracted under dist/oci/<TARGETARCH>/{zedc,zedi,zedsh}
FROM debian:bookworm-slim

ARG TARGETARCH
ARG ZED_VERSION

LABEL org.opencontainers.image.title="ZedPL Toolchain" \
      org.opencontainers.image.description="Zed compiler (zedc), interpreter/JIT (zedi), and shell (zedsh)" \
      org.opencontainers.image.url="https://zedpl.org/" \
      org.opencontainers.image.source="https://github.com/ZedPL/zedc" \
      org.opencontainers.image.version="${ZED_VERSION}" \
      org.opencontainers.image.licenses="MIT"

RUN test -n "${ZED_VERSION}" || { echo "ERROR: ZED_VERSION build-arg must be set" >&2; exit 1; } \
    && apt-get update && apt-get install -y --no-install-recommends ca-certificates lld && rm -rf /var/lib/apt/lists/*

COPY dist/oci/${TARGETARCH}/zedc /usr/local/bin/zedc
COPY dist/oci/${TARGETARCH}/zedi /usr/local/bin/zedi
COPY dist/oci/${TARGETARCH}/zedsh /usr/local/bin/zedsh

RUN chmod 0755 /usr/local/bin/zedc /usr/local/bin/zedi /usr/local/bin/zedsh \
    && if [ -f /etc/shells ] && ! grep -qx '/usr/local/bin/zedsh' /etc/shells; then \
         if [ -s /etc/shells ] && [ "$(tail -c 1 /etc/shells | wc -l)" -eq 0 ]; then \
           printf '\n' >> /etc/shells; \
         fi; \
         printf '/usr/local/bin/zedsh\n' >> /etc/shells; \
       fi

ENTRYPOINT ["/usr/local/bin/zedc"]
CMD ["--help"]
