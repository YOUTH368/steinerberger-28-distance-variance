#!/bin/bash
# Clean source-first isolated replay for the rank-three canonical native package.
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
A="$(cd "${1:-$D/../steinerberger-28-all-dimension-assembly}";pwd)"
P="$(cd "${2:-$D/../steinerberger-28-planar-native}";pwd)"
R="$(cd "${3:-$D/..}";pwd)"
cd "$D"
sha256sum -c PACKAGE-SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c RECEIPT-SHA256SUMS
sha256sum -c NEUTRAL-PASSED-receipt-SHA256SUMS
(cd "$A"; sha256sum -c "$D/PRIOR-SOURCE-SHA256SUMS")
(cd "$P"; sha256sum -c "$D/PLANAR-SOURCE-SHA256SUMS"; sha256sum -c PACKAGE-SHA256SUMS; sha256sum -c RECEIPT-SHA256SUMS; sha256sum -c PASSED-receipt-SHA256SUMS)
(cd "$R"; sha256sum -c "$D/DONOR-SHA256SUMS")
python3 "$P/audit-planar.py" "$R/steinerberger-28-planar/Steinerberger28Planar.lean"
python3 audit-three.py "$R/steinerberger-28-planar/Steinerberger28Planar.lean" "$R/steinerberger-28-dim3/Steinerberger28Dim3.lean"
B="$(mktemp -d)"
trap 'rm -rf "$B"' EXIT
for m in CanonicalIsometry CanonicalBallTransfer CanonicalBallIsometry CanonicalModelDispatch CanonicalShapeMaster; do cp "$A/$m.lean" "$B/"; done
while read -r m; do cp "$P/$m.lean" "$B/"; done < planar-modules.txt
while read -r m; do cp "$D/$m.lean" "$B/"; done < modules.txt
cd "$A"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$(cat "$D/mathlib-commit.txt")"
lake env bash -c '
 set -euo pipefail
 B="$1"; D="$2"
 lean --version | grep -F "Lean (version 4.33.1,"
 export LEAN_PATH="$B:${LEAN_PATH:-}"
 cd "$B"
 for m in CanonicalIsometry CanonicalBallTransfer CanonicalBallIsometry CanonicalModelDispatch CanonicalShapeMaster; do
   lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/$m.olean" "$B/$m.lean"
 done
 for list in planar-modules.txt modules.txt; do
   while read -r m; do
     lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/$m.olean" "$B/$m.lean"
   done < "$D/$list"
 done
' _ "$B" "$D"
