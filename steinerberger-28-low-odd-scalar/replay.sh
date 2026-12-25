#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' 0
for m in EvenMiddleRaw EvenMiddleMath; do cp "../steinerberger-28-middle-even-scalar/$m.lean" "$tmp/"; done
for m in OddMiddleRaw OddMiddleMath; do cp "../steinerberger-28-middle-odd-scalar/$m.lean" "$tmp/"; done
cp OddLowCertificates.lean CLOSURE_SHA256SUMS "$tmp/"
(cd "$tmp"; sha256sum -c CLOSURE_SHA256SUMS)
lake env sh -c 'cd "$1"; export LEAN_PATH="$1:$LEAN_PATH"; for m in EvenMiddleRaw EvenMiddleMath OddMiddleRaw OddMiddleMath OddLowCertificates; do lean -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean"; done' sh "$tmp"
