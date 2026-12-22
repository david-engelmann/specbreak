# Pinned to google/anneal release anneal-v0.2.0-alpha.17 (linux/amd64).
FROM --platform=$BUILDPLATFORM rust:1.99-bookworm AS builder

ARG BUILDARCH
RUN if [ "$BUILDARCH" != "amd64" ]; then \
      apt-get update && apt-get install -y --no-install-recommends gcc-x86-64-linux-gnu libc6-dev-amd64-cross \
      && rm -rf /var/lib/apt/lists/*; \
    fi \
    && rustup target add x86_64-unknown-linux-gnu

ENV CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER=x86_64-linux-gnu-gcc

RUN cargo install --locked --root /out --target x86_64-unknown-linux-gnu cargo-anneal --version 0.2.0-alpha.17

WORKDIR /src
COPY Cargo.toml Cargo.lock ./
COPY src ./src
COPY schemas ./schemas
COPY bindings/python/Cargo.toml ./bindings/python/Cargo.toml
COPY bindings/python/src ./bindings/python/src

RUN cargo build --release --locked --target x86_64-unknown-linux-gnu --bin specbreak-judge \
    && cp /src/target/x86_64-unknown-linux-gnu/release/specbreak-judge /out/bin/specbreak-judge

FROM debian:bookworm-slim

RUN apt-get update && apt-get upgrade -y --no-install-recommends && apt-get install -y --no-install-recommends \
    bubblewrap \
    ca-certificates \
    curl \
    tar \
    util-linux \
    zstd \
    && rm -rf /var/lib/apt/lists/*

COPY --from=builder /out/bin/cargo-anneal /usr/local/bin/cargo-anneal

ENV XDG_CACHE_HOME=/opt/anneal-cache
ENV SPECBREAK_ANNEAL_BIN=/usr/local/bin/cargo-anneal
ENV SPECBREAK_ANNEAL_CACHE=/opt/anneal-cache
ENV HOME=/home/judge

RUN useradd -m -u 1000 -s /bin/sh judge \
    && mkdir -p /opt/anneal-cache /work \
    && chown -R judge:judge /opt/anneal-cache /work

COPY --from=builder /out/bin/specbreak-judge /usr/local/bin/specbreak-judge
RUN printf '#!/bin/sh\nif setarch x86_64 -L true 2>/dev/null; then\n  exec setarch x86_64 -L /usr/local/bin/specbreak-judge "$@"\nfi\nexec /usr/local/bin/specbreak-judge "$@"\n' > /usr/local/bin/specbreak-judge-entry.sh \
    && chmod 755 /usr/local/bin/specbreak-judge-entry.sh

USER judge

RUN curl -fsSL -o /tmp/anneal-toolchain-linux-x86_64.tar.zst \
      https://github.com/google/anneal/releases/download/anneal-toolchain-463c29e117db-2bde6c507895aa84/anneal-toolchain-linux-x86_64.tar.zst \
    && echo "2bde6c507895aa840b51a90936f3ddf821e018bc2949cd261478ae0e62ea47ce  /tmp/anneal-toolchain-linux-x86_64.tar.zst" | sha256sum -c - \
    && cargo-anneal anneal setup --local-archive /tmp/anneal-toolchain-linux-x86_64.tar.zst \
    && rm -f /tmp/anneal-toolchain-linux-x86_64.tar.zst

WORKDIR /work
ENTRYPOINT ["/usr/local/bin/specbreak-judge-entry.sh"]
