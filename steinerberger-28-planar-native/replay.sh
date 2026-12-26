#!/bin/bash
# Source-first compile: the public sibling assembly supplies only exact source
# dependencies and pinned Mathlib. Build every project module into a new dir.
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
A="$(cd "${1:-$D/../steinerberger-28-all-dimension-assembly}";pwd)"
P="$(cd "${2:-$D/../steinerberger-28-planar}";pwd)"
cd "$D"
sha256sum -c PACKAGE-SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c RECEIPT-SHA256SUMS
sha256sum -c PASSED-receipt-SHA256SUMS
(cd "$A"; sha256sum -c "$D/PRIOR-SOURCE-SHA256SUMS")
(cd "$P"; sha256sum -c "$D/DONOR-SHA256SUMS")
python3 audit-planar.py "$P/Steinerberger28Planar.lean"
B="$(mktemp -d)"
trap 'rm -rf "$B"' EXIT
for m in CanonicalIsometry CanonicalBallTransfer CanonicalBallIsometry CanonicalModelDispatch CanonicalShapeMaster; do cp "$A/$m.lean" "$B/"; done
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
  while read -r m; do
    lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/$m.olean" "$B/$m.lean"
  done < "$D/modules.txt"
' _ "$B" "$D"
