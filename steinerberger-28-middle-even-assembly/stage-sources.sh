#!/bin/bash
# Assemble exact historical donor sources in a caller-owned empty build directory.
# No compiled artifact is copied. Old standalone geometry is verified, then removed.
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
B="$(cd "$1";pwd)"
R="$(cd "${2:-$D/..}";pwd)"
A="$(cd "${3:-$R/steinerberger-28-all-dimension-assembly}";pwd)"
P="$R/steinerberger-28-positive-hole"
Q="$R/steinerberger-28-ge33-canonical"
G="$R/steinerberger-28-shell-geometry"
O="$R/steinerberger-28-middle-odd-scalar"
E="$R/steinerberger-28-middle-even-scalar"
V="$R/steinerberger-28-middle-odd"
S="$R/steinerberger-28-dim6"
M="$R/steinerberger-28-middle-even"
(cd "$D";sha256sum -c SOURCE-SHA256SUMS;sha256sum -c RECEIPT-SHA256SUMS)
(cd "$A";sha256sum -c "$D/COMMON-SOURCE-SHA256SUMS")
cat "$P"/BandBase-{1,2,3,4,5}.leanpart > "$B/BandBase.lean"
cat "$P/GeFiveGeometry.lean" "$P/SetPrerequisites.leanpart" "$P/PositiveHoleEvariance.leanpart" > "$B/GeFiveAll.lean"
cat "$Q/UniqueMomentCore.leanpart" "$Q/UniqueMomentZero-A.leanpart" "$Q/UniqueMomentZero-B.leanpart" > "$B/UniqueMomentBase.lean"
cp "$Q"/UniqueSphereIsotropy.lean "$Q"/UniqueVerifiedCoupledGamma.lean "$B/"
for src in GenericSphereHeight AngularActual AngularWronskian AngularSeriesJets AngularActualComparison AngularSeriesBridge AngularExplicitSeries AngularVolumeSeries MiddleShellGeometry; do cp "$G/$src.lean" "$B/"; done
cp "$E"/EvenMiddleRaw.lean "$E"/EvenMiddleMath.lean "$B/"
for src in OddMiddleRaw OddMiddleData OddMiddleMath OddMiddleWrappers OddMiddleDerivative; do cp "$O/$src.lean" "$B/"; done
cp "$V/MiddleOddGeometric.lean" "$B/"
cp "$S"/Dim6SphereHeight.lean "$S"/Dim6HighCutoff.lean "$B/"
cat "$E"/EvenMiddleData.part{1,2} > "$B/EvenMiddleData.lean"
cp "$E/EvenMiddleWrappers.lean" "$B/"
for src in EvenMiddleJet MiddleEvenRadial MiddleEvenStation MiddleEvenErrors MiddleEvenHighCutoff MiddleEvenGeometric; do cp "$M/$src.lean" "$B/"; done
(cd "$B";sha256sum -c "$D/CLOSURE_SHA256SUMS")
python3 "$D/audit-group.py" "$B/MiddleEvenGeometric.lean"
rm "$B/MiddleEvenGeometric.lean"
cp "$D/MiddleEvenGeometricWithCanonical.lean" "$A/CanonicalIsometry.lean" "$B/"
# Check topological import order using explicit source files from the clean stage.
python3 - "$B" "$D/modules.txt" <<'PY'
from pathlib import Path
import re,sys
b=Path(sys.argv[1]); order=Path(sys.argv[2]).read_text().splitlines()
assert len(order)==len(set(order))==33
assert set(order)=={p.stem for p in b.glob('*.lean')}
seen=set()
for m in order:
    for dep in (v for line in re.findall(r'^import\s+([^\n]+)',(b/(m+'.lean')).read_text(),re.M) for v in line.split()):
        assert dep.startswith(('Mathlib','Lean','Batteries','Aesop','Qq','Init','Std','ProofWidgets')) or dep in seen,(m,dep)
    seen.add(m)
print('All 33 exact source modules have a verified serial import order.')
PY
