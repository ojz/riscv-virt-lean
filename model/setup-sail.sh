#!/bin/bash
# Build the Sail compiler from source at a pinned commit, inside WSL.
set -euo pipefail
export DEBIAN_FRONTEND=noninteractive
SAIL_COMMIT=1bd6e8fd0b29e182a28621be6476a0d4724ace4d
apt-get update -qq
apt-get install -y -qq --no-install-recommends build-essential pkg-config libgmp-dev curl ca-certificates \
  ninja-build cmake git opam z3 unzip bubblewrap rsync zlib1g-dev m4 >/dev/null
echo "== apt done"
mkdir -p /root/gen && cd /root/gen
if [ ! -d /root/.opam ]; then
  opam init --yes --no-setup --shell=sh --disable-sandboxing --compiler=5.3.0 >/root/gen/opam-init.log 2>&1
fi
eval $(opam env)
opam install -y dune >/root/gen/opam-dune.log 2>&1
echo "== opam done: $(ocaml -version)"
if [ ! -d sail ]; then git clone -q https://github.com/rems-project/sail.git; fi
cd sail && git fetch -q && git checkout -q $SAIL_COMMIT
opam install sail --deps-only --yes >/root/gen/sail-deps.log 2>&1
make install >/root/gen/sail-install.log 2>&1
echo "== sail done: $(sail --version)"
