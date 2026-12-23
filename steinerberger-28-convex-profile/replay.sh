#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
cp ./*.lean "$D/"
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
for mod in ConvexTwoShellProfileIndependent ConvexTwoShellQuarticScalar ConvexTwoShellProfileAttainment; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$mod.olean" "$D/$mod.lean"
done
