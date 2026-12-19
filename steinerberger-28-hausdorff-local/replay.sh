#!/bin/sh
# SPDX-License-Identifier: MIT
set -eu
cd "$(dirname "$0")"
root="$(cd .. && pwd)"
donor="${1:-$root/steinerberger-28-positive-hole}"
donor="$(cd "$donor" && pwd)"
annulus="$root/steinerberger-28-local-annulus"
sha256sum -c SHA256SUMS
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT HUP INT TERM
cat "$donor"/BandBase-1.leanpart "$donor"/BandBase-2.leanpart "$donor"/BandBase-3.leanpart "$donor"/BandBase-4.leanpart "$donor"/BandBase-5.leanpart > "$D/BandBase.lean"
cat "$annulus/Stein28ActualLocalAnnulus.part1.lean" "$annulus/Stein28ActualLocalAnnulus.part2.lean" > "$D/Stein28ActualLocalAnnulus.lean"
cp "$donor/GeFiveGeometry.lean" "$D/"
(
  cd "$D"
  sha256sum -c <<'EOF'
e8a2ba8d268e22a48e4505bb8ea2de0f3eeb08e2ad70bc26ebb72ecf44aa6e9d  BandBase.lean
a727ab4937314084bf89126fff74fa0c4a59eafb07d907f48ee92d06d4045fa6  Stein28ActualLocalAnnulus.lean
610e998089561ae46fef8415d6bcec44cf5d7f2e98ee7b1574afc2c084ada15c  GeFiveGeometry.lean
EOF
)
lp="$(cd "$donor" && lake env printenv LEAN_PATH)"
lean_bin="$(cd "$donor" && lake env which lean)"
"$lean_bin" --version
for module in BandBase GeFiveGeometry Stein28ActualLocalAnnulus; do
  LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --root="$D" -o "$D/$module.olean" "$D/$module.lean"
done
LEAN_PATH="$D:$lp" "$lean_bin" -j1 -DElab.async=false -DwarningAsError=true --stdin < Stein28HausdorffLocalAllRadii.lean
