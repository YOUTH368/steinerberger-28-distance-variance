#!/bin/bash
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
mode=compile
if [[ "${1:-}" == --dry-run ]]; then mode=dry-run; shift; fi
R="$(cd "${1:-$D/..}";pwd)"
A="$(cd "${2:-$R/steinerberger-28-all-dimension-assembly}";pwd)"
(cd "$D";sha256sum -c PACKAGE-SHA256SUMS)
B="$(mktemp -d)"
trap 'rm -rf "$B"' EXIT
"$D/stage-sources.sh" "$B" "$R" "$A"
if [[ "$mode" == dry-run ]]; then echo 'Source-only dry run PASSED; no Lean compilation.'; exit 0; fi
cd "$A"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$(cat "$D/mathlib-commit.txt")"
lake env bash -c '
 set -euo pipefail
 B="$1"; D="$2"
 lean --version | grep -F "Lean (version 4.33.1,"
 export LEAN_PATH="$B:${LEAN_PATH:-}"
 cd "$B"
 while read -r m; do
   lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/$m.olean" "$B/$m.lean"
 done < "$D/modules.txt"
' _ "$B" "$D"
