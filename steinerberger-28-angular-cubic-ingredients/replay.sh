#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --check SHA256SUMS
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
for file in AngularCubic.lean HeightMoments.lean; do
  LEAN_PATH="$lp" "$lean_bin" -j1 -DwarningAsError=true "$file"
done
