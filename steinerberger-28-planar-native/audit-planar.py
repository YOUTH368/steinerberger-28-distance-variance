from pathlib import Path
import sys
import hashlib
D=Path(__file__).resolve().parent
p=Path(sys.argv[1]) if len(sys.argv)>1 else D.parent/'steinerberger-28-planar'/'Steinerberger28Planar.lean'
a=p.read_bytes().splitlines(keepends=True)
assert len(a)==5584 and a[0]==b'import Mathlib\n'
def sha(x):return hashlib.sha256(x).hexdigest()
print('Exact public native planar',sha(p.read_bytes()),'lines',len(a))
ranges=[(2,814),(815,1246),(1247,2798),(2799,2908),(2909,3546),(3547,4024),(4025,4474),(4475,5076),(5077,len(a))]
assert sorted(i for lo,hi in ranges for i in range(lo,hi+1))==list(range(2,len(a)+1))
for k,(lo,hi) in enumerate(ranges,1):
    expected=b''.join(a[lo-1:hi]); f=D/f'PlanarNativeSlice{k:02d}.lean'; out=f.read_bytes()
    suffix=expected+b'\nend NativeLow\n'; assert out.endswith(suffix),f
    dep='Mathlib' if k==1 else f'PlanarNativeSlice{k-1:02d}'
    fixed=f'import {dep}\n\nset_option warningAsError true\nnamespace NativeLow\n'.encode()
    header=out[:-len(suffix)]
    assert header.startswith(fixed)
    open_lines={line for line in a[:lo-1] if line.startswith(b'open ')}
    carried=header[len(fixed):].splitlines(keepends=True)
    assert all(line in open_lines for line in carried),(f,carried)
    print(f.name,lo,hi,'exact consecutive original body SHA',sha(expected),'whole SHA',sha(out))
print('All nine body ranges independently verified byte-for-byte; every original line after import appears exactly once in source slices.')
