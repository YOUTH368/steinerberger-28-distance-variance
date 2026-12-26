#!/bin/bash
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
cd "$D"
sha256sum -c PACKAGE-SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
python3 verify-replay.py
python3 check-axioms.py RETAINED-AXIOM-REPORTS.log
if [[ "${1:-}" == --dry-run ]]; then echo 'Source and retained receipt dry-run PASSED; no Lean compilation.';exit 0;fi
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$(cat mathlib-commit.txt)"
test "$(cat mathlib-commit.txt)" = 0df444a360eaa60ab8c11dca51a86af692955474
# The exact transitive Git repositories used by the independently verified build.
while IFS=$'\t' read -r p commit url state; do
  [[ "$p" == package ]] && continue
  test "$(git -C ".lake/packages/$p" rev-parse HEAD)" = "$commit"
  test -z "$(git -C ".lake/packages/$p" status --porcelain --untracked-files=no)"
done < EXTERNAL-REVISIONS.tsv
B="$(mktemp -d)"
trap 'rm -rf "$B"' EXIT
mkdir "$B/logs"
while read -r m; do cp "source/$m.lean" "$B/"; done < modules.txt
lake env bash -c '
  set -euo pipefail
  B="$1";D="$2"
  lean --version | grep -F "Lean (version 4.33.1,"
  export LEAN_PATH="$B:${LEAN_PATH:-}"
  cd "$B"
  while read -r m; do
    printf "\nMODULE %s\n" "$m" | tee -a "$B/replay.log"
    rc=0
    lean -j1 -DElab.async=false -DwarningAsError=true --root="$B" -o "$B/$m.olean" "$B/$m.lean" >"$B/logs/$m.log" 2>&1 || rc=$?
    echo "$rc" > "$B/logs/$m.exit"
    cat "$B/logs/$m.log" | tee -a "$B/replay.log"
    test "$rc" = 0
  done < "$D/modules.txt"
  python3 "$D/verify-replay.py" --logs "$B/logs"
  python3 "$D/check-axioms.py" "$B/replay.log" "$D"
' _ "$B" "$D"
