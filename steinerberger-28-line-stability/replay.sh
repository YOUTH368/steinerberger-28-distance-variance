#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT HUP INT TERM
cp ../steinerberger-28-shell/Steinerberger28LineExtended.lean "$tmp/Base.lean"
cp Stein28*.lean SHA256SUMS "$tmp/"
(cd "$tmp"; sha256sum -c SHA256SUMS)
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$path"
export LEAN_SRC_PATH="$tmp:$(lake env printenv LEAN_SRC_PATH)"
lean=$(lake env which lean)
cd "$tmp"
for name in Base Stein28RankTransport Stein28RankExactDeficit Stein28UniformRankTransport Stein28TwoIntervals Stein28TwoIntervalRegion; do
  "$lean" -j1 -DElab.async=false -DwarningAsError=true -o "$name.olean" "$name.lean"
done
