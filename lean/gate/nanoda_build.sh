#!/bin/bash
# Build the two programs of the second-kernel check from source, at pinned commits:
#   nanoda_bin   from github.com/ammkrn/nanoda_lib   (Rust; cargo build --release --locked)
#   lean4export  from github.com/leanprover/lean4export at tag v4.35.0, the toolchain of
#                this project (lake build; needs elan or the toolchain on PATH)
#
# usage: bash gate/nanoda_build.sh [DIR]      (DIR defaults to ../nanoda-tools)
#
# cargo is used when it is on PATH. Without it the build runs in the Docker image named by
# RUST_IMAGE, so nothing is installed on the host. The last lines printed are the two
# paths to pass to gate/nanoda_run.py as NANODA and LEAN4EXPORT, with their sha256.
set -e
NANODA_COMMIT=7aa17cf6d5aca6a298db935f5a317076db2d1e25
LEAN4EXPORT_COMMIT=5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe
RUST_IMAGE=${RUST_IMAGE:-rust@sha256:996ea1f6b13cbc7c6af06cca5e109a178aadc9717bfcd58ca64240f9bbc15e7c}
DIR=$(mkdir -p "${1:-../nanoda-tools}" && cd "${1:-../nanoda-tools}" && pwd)

fetch() {  # fetch URL COMMIT DEST
  [ -d "$3/.git" ] || git clone -q "$1" "$3"
  git -C "$3" fetch -q origin "$2" 2>/dev/null || true
  git -C "$3" checkout -q "$2"
  [ "$(git -C "$3" rev-parse HEAD)" = "$2" ] || { echo "$3 is not at $2"; exit 1; }
}

fetch https://github.com/ammkrn/nanoda_lib.git "$NANODA_COMMIT" "$DIR/nanoda_lib"
fetch https://github.com/leanprover/lean4export.git "$LEAN4EXPORT_COMMIT" "$DIR/lean4export"

if command -v cargo > /dev/null; then
  (cd "$DIR/nanoda_lib" && cargo build --release --locked --bin nanoda_bin)
else
  docker run --rm -u "$(id -u):$(id -g)" -e CARGO_HOME=/w/.cargo -v "$DIR:/w" -w /w/nanoda_lib \
    "$RUST_IMAGE" cargo build --release --locked --bin nanoda_bin
fi
(cd "$DIR/lean4export" && lake build lean4export)

N=$DIR/nanoda_lib/target/release/nanoda_bin
E=$DIR/lean4export/.lake/build/bin/lean4export
echo "NANODA=$N  $(sha256sum "$N" | cut -d' ' -f1)"
echo "LEAN4EXPORT=$E  $(sha256sum "$E" | cut -d' ' -f1)"
