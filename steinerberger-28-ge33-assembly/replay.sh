#!/bin/sh
set -eu
cd "$(dirname "$0")"
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT HUP INT TERM
P="../steinerberger-28-positive-hole"
Q="../steinerberger-28-ge33-canonical"
C="../steinerberger-28-all-dimension-assembly"
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cat "$Q"/UniqueMomentCore.leanpart "$Q"/UniqueMomentZero-A.leanpart "$Q"/UniqueMomentZero-B.leanpart > "$D/UniqueMomentBase.lean"
cat "$Q"/UniqueDGe33Thick-A.leanpart "$Q"/UniqueDGe33Thick-B.leanpart > "$D/UniqueDGe33Thick.lean"
for m in UniqueVerifiedCoupledGamma UniqueSphereIsotropy UniqueThinGeometric UniqueDGe33Final UniqueDGe33Borel; do
  cp "$Q/$m.lean" "$D/"
done
while read -r m; do cp "$C/$m.lean" "$D/"; done < modules-common.txt
cp CanonicalGe33Native.lean CanonicalGe33Completed.lean CLOSURE_SHA256SUMS "$D/"
(cd "$D"; sha256sum -c CLOSURE_SHA256SUMS)
# Exact pinned Lean/mathlib must already be installed as documented.
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
cat modules-native.txt modules-common.txt | while read -r m; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$m.olean" "$D/$m.lean"
done
for m in CanonicalGe33Native CanonicalGe33Completed; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$m.olean" "$D/$m.lean"
done
