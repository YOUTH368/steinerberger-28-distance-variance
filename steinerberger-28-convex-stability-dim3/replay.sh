#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
cp ../steinerberger-28-convex-stability/ConvexGeometryCore.lean "$D/"
Q=../steinerberger-28-convex-optimality
cp "$Q"/RadialLawFubini.lean "$Q"/MixtureJensenScalar.lean "$Q"/InverseMomentCap.lean "$Q"/RadialPotentialComparison.lean "$D/"
cp ./*.lean CLOSURE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c CLOSURE_SHA256SUMS)
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
while read -r checksum src; do
  out="$(basename "$src" .lean).olean"
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$out" "$D/$src"
done < CLOSURE_SHA256SUMS
