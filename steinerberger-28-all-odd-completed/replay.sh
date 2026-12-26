#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
OLD="$(pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
P="../steinerberger-28-positive-hole"
Q="../steinerberger-28-ge33-canonical"
G="../steinerberger-28-shell-geometry"
O="../steinerberger-28-middle-odd-scalar"
E="../steinerberger-28-middle-even-scalar"
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$D/GeFiveAll.lean"
cat "$Q"/UniqueMomentCore.leanpart "$Q"/UniqueMomentZero-A.leanpart "$Q"/UniqueMomentZero-B.leanpart > "$D/UniqueMomentBase.lean"
cp "$Q"/UniqueSphereIsotropy.lean "$Q"/UniqueVerifiedCoupledGamma.lean "$D/"
for src in GenericSphereHeight.lean AngularActual.lean AngularWronskian.lean AngularSeriesJets.lean AngularActualComparison.lean AngularSeriesBridge.lean AngularExplicitSeries.lean AngularVolumeSeries.lean MiddleShellGeometry.lean; do
  cp "$G/$src" "$D/"
done
cp "$E"/EvenMiddleRaw.lean "$E"/EvenMiddleMath.lean "$D/"
for src in OddMiddleRaw.lean OddMiddleData.lean OddMiddleMath.lean OddMiddleWrappers.lean OddMiddleDerivative.lean; do
  cp "$O/$src" "$D/"
done
cp ../steinerberger-28-middle-odd/MiddleOddGeometric.lean "$D/"
cp NATIVE-CLOSURE-SHA256SUMS "$D/CLOSURE_SHA256SUMS"
cp ../steinerberger-28-middle-odd-assembly/CanonicalIsometry.lean "$D/"
cp ../steinerberger-28-middle-odd-assembly/CanonicalMidOddNative.lean "$D/"
cp ../steinerberger-28-low-odd-scalar/OddLowCertificates.lean "$D/"
cp ../steinerberger-28-all-odd-assembly/CanonicalLowOddAndAllGroupedDraft.lean "$D/"
A="../steinerberger-28-all-dimension-assembly"
while read -r src; do cp "$A/$src.lean" "$D/"; done < COMMON-MODULES.txt
(cd "$D" && sha256sum -c "$OLD/COMMON-SHA256SUMS")
cp CanonicalOddCompletedDraft.lean "$D/"
(cd "$D" && sha256sum -c "$OLD/SUPPLEMENT-SHA256SUMS")
(cd "$D" && sha256sum -c CLOSURE_SHA256SUMS)
lp="$(lake env printenv LEAN_PATH)"
lean_bin="$(lake env which lean)"
while read -r checksum src; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/${src%.lean}.olean" "$D/$src"
done < NATIVE-CLOSURE-SHA256SUMS
for src in CanonicalIsometry CanonicalMidOddNative OddLowCertificates CanonicalLowOddAndAllGroupedDraft; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$src.olean" "$D/$src.lean"
done
while read -r src; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$src.olean" "$D/$src.lean"
done < COMMON-MODULES.txt
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/CanonicalOddCompletedDraft.olean" "$D/CanonicalOddCompletedDraft.lean"
