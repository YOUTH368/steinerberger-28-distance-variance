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
# Shared prior geometry, with exact source reconstruction and hashes.
P=../steinerberger-28-positive-hole
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cp CanonicalBallCapped.lean CAPPED_CLOSURE_SHA256SUMS "$D/"
(cd "$D" && sha256sum -c CAPPED_CLOSURE_SHA256SUMS)
while read -r checksum src; do
  out="$(basename "$src" .lean).olean"
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$out" "$D/$src"
done < CAPPED_CLOSURE_SHA256SUMS
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/MixtureJensenScalar.olean" MixtureJensenScalar.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/ConvexLightTransport.olean" ConvexLightTransport.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/RadialPotentialComparison.olean" RadialPotentialComparison.lean
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true -o "$D/ConvexActualWiringConditional.olean" ConvexActualWiringConditional.lean
cp ConvexUnconditionalIntegrated.lean "$D/"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/ConvexUnconditionalIntegrated.olean" "$D/ConvexUnconditionalIntegrated.lean"
cp ActualRadialComparisonShort.lean "$D/"
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/ActualRadialComparisonShort.olean" "$D/ActualRadialComparisonShort.lean"
