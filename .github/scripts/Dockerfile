# SPDX-License-Identifier: Apache-2.0

FROM debian:trixie AS base

# Install prerequisites
RUN apt-get update && apt-get install -y --no-install-recommends \
    autoconf \
    automake \
    autotools-dev \
    bc bison \
    build-essential \
    ccache \
    cmake \
    curl \
    cpanminus \
    device-tree-compiler \
    flex \
    gawk \
    git \
    gperf \
    help2man \
    libexpat-dev \
    libfl-dev \
    libfl2 \
    liblz4-dev \
    libgmp-dev \
    libmpc-dev \
    libmpfr-dev \
    libtool \
    libpython3-all-dev \
    make \
    ninja-build \
    patchutils \
    pkg-config \
    python3 \
    python3-dev \
    python3-pip \
    python3-venv \
    sudo \
    texinfo \
    tree \
    wget \
    zlib1g \
    zlib1g-dev \
    zip \
    libbit-vector-perl \
    meson

RUN cpanm File::Slurp
RUN cpanm --notest Module::Pluggable
RUN cpanm Bit::Vector Capture::Tiny DateTime DateTime::Format::W3CDTF Devel::Cover Digest::MD5 File::Spec JSON::XS Memory::Process Time::HiRes

FROM base AS riscv-toolchain-build
ARG RISCV_TOOLCHAIN_VERSION=317ee3dd0f45156fbfbd112db9899e0933fb2911
# Clone and build RISC-V toolchain
RUN git clone https://github.com/riscv-collab/riscv-gnu-toolchain.git riscv
# This is a workaround for unstable upstream dependency servers
RUN cd riscv && git checkout "${RISCV_TOOLCHAIN_VERSION}" && sed -i \
  -e 's#url = https://sourceware.org/git/binutils-gdb.git#url = git://sourceware.org/git/binutils-gdb.git#' \
  -e 's#url = https://sourceware.org/git/glibc.git#url = git://sourceware.org/git/glibc.git#' \
  -e 's#url = https://gcc.gnu.org/git/gcc.git#url = git://gcc.gnu.org/git/gcc.git#' \
  -e 's#url = https://sourceware.org/git/newlib-cygwin.git#url = git://sourceware.org/git/newlib-cygwin.git#' \
  .gitmodules
RUN cd riscv && ./configure --prefix=/opt/riscv --enable-multilib && \
  make -j$(nproc) && \
  cd .. && \
  rm -rf riscv

FROM base AS verilator-build
ARG VERILATOR_VERSION=bbb60a403932a9f695cb6ff001ceb73de6ad9234
ENV VERILATOR_VERSION=$VERILATOR_VERSION

# Clone and build Verilator
RUN git clone https://github.com/verilator/verilator verilator && \
  cd verilator && \
  git checkout ${VERILATOR_VERSION} && \
  autoconf && \
  ./configure --prefix=/opt/verilator && \
  make -j $(nproc) && \
  make install && \
  cd .. && \
  rm -rf verilator

FROM base AS openocd-build
ARG OPENOCD_VERSION=121c916fc98ef93c8fe3eb6fedfc966ac84045be
ENV OPENOCD_VERSION=$OPENOCD_VERSION

# Clone and build OpenOCD
RUN git clone https://github.com/antmicro/openocd openocd && \
  cd openocd && \
  git checkout ${OPENOCD_VERSION} && \
  ./bootstrap && \
  ./configure --prefix=/opt/openocd --enable-remote-bitbang CFLAGS="-Wno-error=misleading-indentation -Wno-error=stringop-overflow" && \
  make -j$(nproc) && \
  make install && \
  cd .. && \
  rm -rf openocd

FROM base AS renode-build
ARG RENODE_VERSION=1.17.1+20261214git9635e0025
ENV RENODE_VERSION=$RENODE_VERSION

# Download and unpack Renode
RUN wget https://builds.renode.io/renode-${RENODE_VERSION}.linux-portable.tar.gz && \
  mv renode-*.tar.gz /opt/renode.tar.gz && \
  mkdir -p /opt/renode && \
  tar -zxvf /opt/renode.tar.gz --strip-components=1 -C /opt/renode && \
  rm /opt/renode.tar.gz

FROM base AS spike-build
ARG SPIKE_VERSION=d70ea67df7e85a8d92a8baa254afde67c33c43a9
ENV SPIKE_VERSION=$SPIKE_VERSION

# spike-veer-el2.patch makes the CSRs of Spike match those of VeeR EL2.
# The image tag is computed from this file only, so the checksum of the
# patch is kept here: a change to the patch must update it.
ARG SPIKE_PATCH_SHA256=fdadc83eee4271368d813dd5ef3af00ca730647480b55ec048dcc508b5612e22
COPY .github/scripts/spike-veer-el2.patch /tmp/spike-veer-el2.patch

# Clone and build Spike
# FIXME: sed replacements in this part should be done in a VeeR-specific Spike fork
#
# Rationale: VeeR pulls down bits 31 and 30 of pmpaddrn CSRs to 0.
# This change is required so that we don't get mismatches related
# to read/write operations on PMP CSRs:
#
#   Mismatch[1]:
#   ISS[23] : pc[80000068] csrrw   a1, pmpaddr0, a1: a1:f75f83f1 c944_pmpaddr0:2000044f
#   HDL[23] : pc[80000068] : a1:375f83f1 c3b0:2000044f
RUN git clone https://github.com/riscv-software-src/riscv-isa-sim spike && \
  cd spike && \
  git checkout ${SPIKE_VERSION} && \
  sed -i 's/((reg_t(1) << (MAX_PADDR_BITS - PMP_SHIFT)) - 1);/0x3fffffff;/g' riscv/csrs.cc && \
  sed -i 's/return (addr >> MAX_PADDR_BITS) == 0;/return (addr >> 32) == 0;/g' riscv/sim.cc && \
  echo "${SPIKE_PATCH_SHA256}  /tmp/spike-veer-el2.patch" | sha256sum -c - && \
  git apply /tmp/spike-veer-el2.patch && \
  rm /tmp/spike-veer-el2.patch && \
  mkdir build && \
  cd build && \
  ../configure --prefix=/opt/spike && \
  make -j$(nproc) && \
  make install && \
  cd ../.. && \
  rm -rf /opt/spike/include /opt/spike/lib spike

FROM base AS zephyr-build
ARG ZEPHYR_VERSION=v4.5.0
ENV ZEPHYR_VERSION=$ZEPHYR_VERSION

RUN mkdir /opt/zephyrproject && \
  cd /opt/zephyrproject && \
  python3 -m venv .venv && \
  . .venv/bin/activate && \
  pip install west && \
  west init -m https://github.com/zephyrproject-rtos/zephyr --mr $ZEPHYR_VERSION . && \
  west config manifest.project-filter -- '-.*' && \
  west update && \
  west packages pip --install && \
  cd zephyr && \
  west sdk install -t riscv64-zephyr-elf -b /opt/zephyrproject

FROM base AS aggregate

COPY --from=riscv-toolchain-build /opt/riscv /opt/riscv
COPY --from=renode-build /opt/renode /opt/renode
COPY --from=verilator-build /opt/verilator /opt/verilator
COPY --from=openocd-build /opt/openocd /opt/openocd
COPY --from=spike-build /opt/spike /opt/spike
COPY --from=zephyr-build /opt/zephyrproject /opt/zephyrproject

ENV PATH="$PATH:/opt/riscv/bin:/opt/renode:/opt/verilator/bin:/opt/openocd/bin:/opt/spike/bin"
ENV ZEPHYR_VENV_BASE="/opt/zephyrproject"
ENV ZEPHYR_BASE="/opt/zephyrproject/zephyr"
ENV ZEPHYR_SDK_INSTALL_DIR="/opt/zephyrproject"
RUN riscv64-unknown-elf-gcc --version
RUN verilator --version
RUN openocd --version
RUN renode --version
RUN spike 2>&1 | head -n1
RUN . $ZEPHYR_VENV_BASE/.venv/bin/activate && cat $(dirname $(west manifest --path))/VERSION
