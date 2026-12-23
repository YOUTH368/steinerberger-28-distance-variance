#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT HUP INT TERM
cp ../steinerberger-28-angular-cubic-actual/Octic.lean ../steinerberger-28-angular-cubic-actual/AngularCubic.lean "$d/"
cp ./*.lean CLOSURE_SHA256SUMS "$d/"
(cd "$d"; sha256sum -c CLOSURE_SHA256SUMS)
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
while read -r checksum src; do
  LEAN_PATH="$d:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$d" -o "$d/${src%.lean}.olean" "$d/$src"
done < CLOSURE_SHA256SUMS
