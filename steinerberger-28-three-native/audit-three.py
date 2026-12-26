from pathlib import Path
import hashlib,json,re,sys
D=Path(__file__).resolve().parent
assert len(sys.argv)==3, 'usage: audit-three.py PLANAR_ORIGINAL D3_ORIGINAL'
p=Path(sys.argv[1]); q=Path(sys.argv[2])
a=p.read_bytes().splitlines(keepends=True)
b=q.read_bytes().splitlines(keepends=True)
assert len(b)==4715
def sha(x): return hashlib.sha256(x).hexdigest()
def span(lines,lo,hi): return b''.join(lines[lo-1:hi])
assert span(a,2,2908)==span(b,2,2908)
print('Common original prefix lines2–2908 byte-identical',len(span(b,2,2908)),sha(span(b,2,2908)))
print('Original d3 source',sha(q.read_bytes()),'lines',len(b))
rm=json.loads((D/'provided-declarations.json').read_text())
assert len(rm)==9
skip=set()
for d in rm:
    s=span(a,*d['source_planar']); t=span(b,*d['source_three'])
    assert s.rstrip()==t.rstrip() and sha(s.rstrip())==d['declaration_sha256']
    l,h=d['source_three']; lo,hi=d['skipped_lines']; assert lo>2908 and hi==h and lo<=l
    if lo<l:
        doc=span(b,lo,l-1).strip()
        assert doc.startswith(b'/--') and doc.endswith(b'-/') and doc.count(b'/-')==doc.count(b'-/')==1
        print('Skipped preceding documentation only',lo,l-1)
    skip.update(range(lo,hi+1))
    print('Duplicate exact declaration bodies',d['name'],'raw ranges equal:',s==t,'body SHA',d['declaration_sha256'])
ranges=[(2909,3563),(3564,4006),(4007,4544),(4545,4715)]
assert sorted(i for lo,hi in ranges for i in range(lo,hi+1))==list(range(2909,len(b)+1))
open_lines={line for line in b if line.startswith(b'open ')}
for k,(lo,hi) in enumerate(ranges,1):
    expected=b''.join(line for i,line in enumerate(b[lo-1:hi],lo) if i not in skip)
    f=D/f'ThreeNativeSlice{k:02d}.lean'
    out=f.read_bytes()
    suffix=expected+b'\nend NativeLow\n'
    assert out.endswith(suffix),f
    header=out[:-len(suffix)]
    dep='PlanarNativeSlice09' if k==1 else f'ThreeNativeSlice{k-1:02d}'
    fixed=f'import {dep}\n\nset_option warningAsError true\nnamespace NativeLow\n'.encode()
    assert header.startswith(fixed)
    carried=header[len(fixed):].splitlines(keepends=True)
    assert all(line in open_lines for line in carried), (f,carried)
    print(f.name,lo,hi,'exact transformed original body SHA',sha(expected),'whole SHA',sha(out))
print('All native d3 slices independently reconstructed from exact source range bodies and doc removals, no other math body changes.')
