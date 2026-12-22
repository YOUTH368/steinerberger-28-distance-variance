#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/DirectionRadiusProduct.olean" DirectionRadiusProduct.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/StarBodyNormalized.olean" StarBodyNormalized.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/StarBodySquaredScale.olean" StarBodySquaredScale.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/InverseMomentCap.olean" InverseMomentCap.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/RadialLawFubini.olean" RadialLawFubini.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/RelativeVolume.olean" RelativeVolume.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/CanonicalBallAux.olean" CanonicalBallAux.lean
