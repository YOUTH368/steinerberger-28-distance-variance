#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' 0
cp WeakFirstMoment.lean WeakPairMoment.lean "$tmp"/
lake env sh -c 'cd "$1"; export LEAN_PATH="$1:$LEAN_PATH"; lean -j1 -DElab.async=false -DwarningAsError=true -o WeakFirstMoment.olean WeakFirstMoment.lean; lean -j1 -DElab.async=false -DwarningAsError=true -o WeakPairMoment.olean WeakPairMoment.lean' sh "$tmp"
