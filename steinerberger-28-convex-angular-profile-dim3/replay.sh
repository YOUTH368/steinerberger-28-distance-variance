#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT HUP INT TERM
cp ./*.lean modules.txt CLOSURE_SHA256SUMS "$d/"
(cd "$d"; sha256sum -c CLOSURE_SHA256SUMS)
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
while read -r m; do
  LEAN_PATH="$d:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$d" -o "$d/$m.olean" "$d/$m.lean"
done < modules.txt
