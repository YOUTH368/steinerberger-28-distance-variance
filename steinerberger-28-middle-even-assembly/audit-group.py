#!/usr/bin/env python3
"""Check exact original native proof bodies after imports/SPDX lifting."""
import hashlib
from pathlib import Path
import sys
assert len(sys.argv)==2, 'usage: audit-group.py HISTORICAL_MIDDLE_EVEN_GEOMETRY_SOURCE'
D=Path(__file__).resolve().parent
G=(D/'MiddleEvenGeometricWithCanonical.lean').read_bytes()
def body(src):
    return b'\n'.join(l for l in src.splitlines() if not l.startswith((b'import ',b'/- SPDX-License-Identifier:'))).strip(b'\n')
def sub(name):
    beg=f'/- Begin {name} source (imports lifted). -/'.encode()
    end=f'/- End original {name} source. -/'.encode()
    assert G.count(beg)==G.count(end)==1
    return G.split(beg,1)[1].split(end,1)[0].strip(b'\n')
for name, p in [('MiddleEvenGeometric',Path(sys.argv[1])),('CanonicalMidEvenNative',D/'CanonicalMidEvenNative.leanpart')]:
    b=body(p.read_bytes())
    assert b==sub(name),name
    print(name, 'exact non-import/SPDX original body SHA',hashlib.sha256(b).hexdigest())
assert [line for line in G.splitlines() if line.startswith(b'import ')]==[b'import MiddleEvenErrors',b'import MiddleEvenHighCutoff',b'import CanonicalIsometry']
print('Exact grouped body and import preservation verified.')
