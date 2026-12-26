#!/bin/bash
set -euo pipefail
D="$(cd "$(dirname "$0")";pwd)"
B="$(cd "$1";pwd)"
R="$(cd "${2:-$D/..}";pwd)"
A="$(cd "${3:-$R/steinerberger-28-all-dimension-assembly}";pwd)"
M="$(cd "${4:-$R/steinerberger-28-middle-even-assembly}";pwd)"
G="$(cd "${5:-$R/steinerberger-28-low-even-grouped}";pwd)"
(cd "$D";sha256sum -c SOURCE-SHA256SUMS;sha256sum -c AUTHOR-RECEIPT-SHA256SUMS;sha256sum -c NEUTRAL-RECEIPT-SHA256SUMS;for f in *.exit;do test "$(cat "$f")" = 0;done)
(cd "$A";sha256sum -c "$D/COMMON-SOURCE-SHA256SUMS")
(cd "$M";sha256sum -c PACKAGE-SHA256SUMS;sha256sum -c "$D/MIDDLE-GROUP-SOURCE-SHA256SUMS";cmp CLOSURE_SHA256SUMS "$D/MIDDLE-CLOSURE-SHA256SUMS";cmp modules.txt "$D/middle-modules.txt")
(cd "$G";sha256sum -c SHA256SUMS;sha256sum -c "$D/SCALAR-SOURCE-SHA256SUMS")
"$M/stage-sources.sh" "$B" "$R" "$A"
while read -r m; do cp "$G/$m.lean" "$B/"; done < "$D/scalar-modules.txt"
while read -r m; do cp "$D/$m.lean" "$B/"; done < "$D/modules.txt"
python3 - "$B" "$D" <<'PY'
from pathlib import Path
import re,sys
b=Path(sys.argv[1]);d=Path(sys.argv[2])
order=[m for f in ['middle-modules.txt','scalar-modules.txt','modules.txt'] for m in (d/f).read_text().splitlines()]
assert len(order)==len(set(order))==40
assert set(order)=={p.stem for p in b.glob('*.lean')}
seen=set()
for m in order:
 for dep in (v for line in re.findall(r'^import\s+([^\n]+)',(b/(m+'.lean')).read_text(),re.M) for v in line.split()):
  assert dep.startswith(('Mathlib','Lean','Batteries','Aesop','Qq','Init','Std','ProofWidgets')) or dep in seen,(m,dep)
 seen.add(m)
print('All 40 exact source modules have a verified serial import order.')
PY
