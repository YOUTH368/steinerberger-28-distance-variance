#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
repo="${PREREQ_ROOT:-..}"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT HUP INT TERM
P="$repo/steinerberger-28-positive-hole"
Q="$repo/steinerberger-28-ge33-canonical"
cat "$P"/BandBase-1.leanpart "$P"/BandBase-2.leanpart "$P"/BandBase-3.leanpart "$P"/BandBase-4.leanpart "$P"/BandBase-5.leanpart > "$d/BandBase.lean"
cat "$P"/GeFiveGeometry.lean "$P"/SetPrerequisites.leanpart "$P"/PositiveHoleEvariance.leanpart > "$d/GeFiveAll.lean"
cat "$Q"/UniqueMomentCore.leanpart "$Q"/UniqueMomentZero-A.leanpart "$Q"/UniqueMomentZero-B.leanpart > "$d/UniqueMomentBase.lean"
while IFS= read -r src; do
  cp "$repo/$src" "$d/"
done < PREREQUISITES
cp ./*.lean CLOSURE_SHA256SUMS "$d/"
(cd "$d"; sha256sum -c CLOSURE_SHA256SUMS)
lp="${LEAN_DEP_PATH:-$(lake env printenv LEAN_PATH)}"
lean_bin="${LEAN_BIN:-$(lake env which lean)}"
while read -r checksum src; do
  printf '\n==> %s\n' "$src"
  LEAN_PATH="$d:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$d" -o "$d/${src%.lean}.olean" "$d/$src"
done < CLOSURE_SHA256SUMS
