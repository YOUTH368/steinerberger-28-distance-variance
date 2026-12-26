#!/bin/bash
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
mode=compile
if [[ "${1:-}" == --dry-run ]];then mode=dry-run;shift;fi
U="$(cd "${1:-$D/../steinerberger-28-unified}";pwd)"
cd "$D"
sha256sum -c PACKAGE-SHA256SUMS
sha256sum -c LOCAL-SOURCE-SHA256SUMS
sha256sum -c RECEIPT-SHA256SUMS
(cd "$U";sha256sum -c "$D/UNIFIED-SOURCE-SHA256SUMS")
B="$(mktemp -d)"
trap 'rm -rf "$B"' EXIT
while IFS=$'\t' read -r kind m;do
 if [[ "$kind" == unified ]];then cp "$U/source/$m.lean" "$B/"
 elif [[ "$kind" == local ]];then cp "$D/source/$m.lean" "$B/"
 else echo "Invalid source location $kind";exit 1;fi
done < modules.tsv
python3 verify-replay.py "$B" retained "$U"
if [[ "$mode" == dry-run ]];then echo 'Source/receipt-only dry-run PASSED; no Lean compilation.';exit 0;fi
cd "$U"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(cat "$D/mathlib-commit.txt")" = 0df444a360eaa60ab8c11dca51a86af692955474
while IFS=$'\t' read -r p commit url state;do
 [[ "$p" == package ]] && continue
 test "$(git -C ".lake/packages/$p" rev-parse HEAD)" = "$commit"
 test -z "$(git -C ".lake/packages/$p" status --porcelain --untracked-files=no)"
done < "$D/EXTERNAL-REVISIONS.tsv"
mkdir "$B/logs"
lake env bash -c '
 set -euo pipefail
 B="$1"; D="$2"
 lean --version | grep -F "Lean (version 4.33.1,"
 export LEAN_PATH="$B:${LEAN_PATH:-}"
 cd "$B"
 while IFS=$'"'"'\t'"'"' read -r kind m;do
   printf "\nMODULE %s\n" "$m"
   rc=0
   lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/$m.olean" "$B/$m.lean" >"$B/logs/$m.log" 2>&1 || rc=$?
   echo "$rc" > "$B/logs/$m.exit"
   cat "$B/logs/$m.log"
   test "$rc" = 0
 done < "$D/modules.tsv"
 python3 "$D/verify-replay.py" "$B" fresh
' _ "$B" "$D"
