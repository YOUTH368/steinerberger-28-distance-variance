#!/usr/bin/env python3
"""Source graph and strict replay receipt checker for finite thin-window certificates and actual rank-six extension."""
from pathlib import Path
import csv,re,sys,hashlib
if not __debug__:raise SystemExit('Do not run with Python -O or PYTHONOPTIMIZE')
D=Path(__file__).resolve().parent
B=Path(sys.argv[1])
mode=sys.argv[2] if len(sys.argv)>2 else 'retained'
U=Path(sys.argv[3]) if len(sys.argv)>3 else None
rows=[l.split('\t') for l in (D/'modules.tsv').read_text().splitlines()]
modules=[m for _,m in rows];seen=set();expected={}
assert len(modules)==len(set(modules))==11 and modules[-1]=='SixStationExtendedRoot'
assert set(modules)=={p.stem for p in B.glob('*.lean')}
for m in modules:
 s=(B/(m+'.lean')).read_text()
 for dep in (v for line in re.findall(r'^import\s+([^\n]+)',s,re.M) for v in line.split()):
  assert dep.startswith(('Mathlib','Lean','Batteries','Aesop','Qq','Init','Std','ProofWidgets')) or dep in seen,(m,dep)
 seen.add(m)
 expected[m]=re.findall(r'^\s*#print axioms\s+([^\s]+)',s,re.M)
assert sum(map(len,expected.values()))==66
print('11-module exact topological source graph, 66 axiom-print directives.')
pattern=re.compile(r"(?m)^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))[ \t]*\r?$")
def audit(m,log,receipt,progress_ok=False):
 rc=receipt.read_text().strip()
 assert rc=='0' or (progress_ok and re.match(r'^(PASS|REUSED) '+re.escape(m)+r'\s',rc)),(m,'missing/invalid exit')
 s=log.read_text()
 assert not re.search(r'\b(?:error:|warning:|sorryAx)\b',s),(m,'unexpected diagnostic')
 found=pattern.findall(s)
 assert len(found)==len(expected[m]),(m,len(found),len(expected[m]))
 assert len(re.findall(r'depends on axioms:|does not depend on any axioms',s))==len(found),(m,'malformed axiom report')
 for want,(name,axioms,free) in zip(expected[m],found):
  want=want.removeprefix('_root_.')
  assert name==want or name.endswith('.'+want),(m,want,name)
  names=set(a.strip() for a in axioms.split(',') if a.strip())
  assert names<={'propext','Classical.choice','Quot.sound'},(m,name,names)
  assert (free and not names) or (not free and names),(m,name,'empty/nonempty axiom report mismatch')
 return len(found)
total=0
if mode=='fresh':
 for m in modules:total+=audit(m,B/'logs'/(m+'.log'),B/'logs'/(m+'.exit'))
else:
 assert U is not None
 unified={r['module']:r for r in csv.DictReader((U/'PREREQUISITE-VERIFICATION.tsv').open(),delimiter='\t')}
 local={r['module']:r for r in csv.DictReader((D/'SOURCE-OBJECT-RECEIPTS.tsv').open(),delimiter='\t')}
 assert len(local)==8
 for kind,m in rows:
  if kind=='local':
   r=local[m]
   assert r['source_sha256']==hashlib.sha256((B/(m+'.lean')).read_bytes()).hexdigest()
   assert r['first_object_sha256']==r['matched_object_sha256']
   k,l=r['first_receipt_label'],r['second_receipt_label']
   audit(m,D/'receipts'/f'{m}.{k}.log',D/'receipts'/f'{m}.{k}.exit')
   total+=audit(m,D/'receipts'/f'{m}.{l}.log',D/'receipts'/f'{m}.{l}.exit')
  else:
   r=unified[m]
   assert r['source_sha256']==hashlib.sha256((B/(m+'.lean')).read_bytes()).hexdigest()
   assert r['accepted_object_sha256']==r['matched_independent_object_sha256']
   total+=audit(m,U/r['strict_log'],U/r['strict_exit_or_progress'],True)
assert total==66
print('PASS 11 modules / 66 expected axiom checkpoints (axiom-free or standard only).')
print('Fresh compiler output verified.' if mode=='fresh' else 'Retained exact-source receipt audit only; no new Lean compile.')
