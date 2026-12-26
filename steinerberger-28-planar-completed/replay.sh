#!/bin/bash
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
A="$(cd "$D/../steinerberger-28-all-dimension-assembly";pwd)"
N="$(cd "$D/../steinerberger-28-planar-native";pwd)"
cd "$D"
sha256sum -c SHA256SUMS
B="$(mktemp -d)"; trap 'rm -rf "$B"' EXIT
while IFS=$'\t' read -r kind m; do
  if [ "$kind" = assembly ]; then cp "$A/$m.lean" "$B/"; else cp "$N/$m.lean" "$B/"; fi
done < MODULES.tsv
(cd "$B"; sha256sum -c "$D/PREREQUISITES-SHA256SUMS")
cp CompletedMainPlanar.lean "$B/"
cd "$A"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lake env bash -c 'set -euo pipefail; B="$1"; D="$2"; cd "$B"; export LEAN_PATH="$B:$LEAN_PATH"; while IFS=$'"'"'\t'"'"' read -r kind m; do lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/$m.olean" "$B/$m.lean"; done < "$D/MODULES.tsv"; lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/CompletedMainPlanar.olean" "$B/CompletedMainPlanar.lean"' _ "$B" "$D"
