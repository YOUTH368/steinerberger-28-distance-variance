#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' 0
cp ../steinerberger-28-shell/Steinerberger28LineExtended.lean "$tmp/"
for m in CanonicalIsometry CanonicalModelDispatch CanonicalFromSharp CanonicalShellEquality EvenCertificateTransfer CanonicalBallTransfer CanonicalBallIsometry CanonicalShapeMaster CanonicalShapeValue CanonicalDilation CanonicalLineNative CanonicalLineAnySpace CanonicalPositiveValue CanonicalLineMaster CanonicalDilationSharp CanonicalCompletedMeasurable UnitSharpValue UnitSharpIsometry UnitSharpCompleted CanonicalScaleShape CanonicalUnitShape CompletedMainFromUnit UnitSharpLine CompletedMainLine CanonicalOpenDomains CanonicalDomainInfimum; do
  cp "$m.lean" "$tmp/"
done
lake env sh -c 'cd "$1"; export LEAN_PATH="$1:$LEAN_PATH"; for m in CanonicalIsometry CanonicalModelDispatch CanonicalFromSharp CanonicalShellEquality EvenCertificateTransfer CanonicalBallTransfer CanonicalBallIsometry CanonicalShapeMaster CanonicalShapeValue CanonicalDilation Steinerberger28LineExtended CanonicalLineNative CanonicalLineAnySpace CanonicalPositiveValue CanonicalLineMaster CanonicalDilationSharp CanonicalCompletedMeasurable UnitSharpValue UnitSharpIsometry UnitSharpCompleted CanonicalScaleShape CanonicalUnitShape CompletedMainFromUnit UnitSharpLine CompletedMainLine CanonicalOpenDomains CanonicalDomainInfimum; do lean -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean"; done' sh "$tmp"
