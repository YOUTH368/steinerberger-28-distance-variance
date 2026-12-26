#!/usr/bin/env python3
"""Exact 53-source companion replay and retained-receipt checker."""
from pathlib import Path
import csv,re,sys,hashlib
if not __debug__:raise SystemExit('Do not run with Python -O or PYTHONOPTIMIZE')
D=Path(__file__).resolve().parent
B=Path(sys.argv[1]);mode=sys.argv[2] if len(sys.argv)>2 else 'retained'
assert mode in ('retained','fresh'),mode
rows=[l.split('\t') for l in (D/'modules.tsv').read_text().splitlines()]
modules=[m for _,m in rows];seen=set();expected={}
assert len(modules)==len(set(modules))==53 and modules[-1]=='EvenFullStationRoot'
assert set(modules)=={p.stem for p in B.glob('*.lean')}
for m in modules:
 s=(B/(m+'.lean')).read_text()
 for dep in (v for line in re.findall(r'^import\s+([^\n]+)',s,re.M) for v in line.split()):
  assert dep.startswith(('Mathlib','Lean','Batteries','Aesop','Qq','Init','Std','ProofWidgets')) or dep in seen,(m,dep)
 seen.add(m)
 expected[m]=re.findall(r'^\s*#print axioms\s+([^\s]+)',s,re.M)
assert sum(map(len,expected.values()))==508
print('53-module exact transitive source graph (41 unified, 7 prior, 5 local), 508 axiom-print directives.')
pattern=re.compile(r"(?m)^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))[ \t]*\r?$")
def audit(m,log,exitp):
 assert exitp.read_text().strip()=='0',(m,'missing/nonzero exit')
 s=log.read_text()
 assert not re.search(r'(?mi)^(?:error:|warning:|[^\n]+:\d+:\d+: (?:error|warning):)|\bsorryAx\b',s),(m,'unexpected diagnostic')
 found=pattern.findall(s)
 assert len(found)==len(expected[m]),(m,len(found),len(expected[m]))
 assert len(re.findall(r'depends on axioms:|does not depend on any axioms',s))==len(found),(m,'malformed/extra axiom report')
 for want,(name,axioms,free) in zip(expected[m],found):
  want=want.removeprefix('_root_.')
  assert name==want or name.endswith('.'+want),(m,want,name)
  names=set(a.strip() for a in axioms.split(',') if a.strip())
  assert names<={'propext','Classical.choice','Quot.sound'},(m,name,names)
  assert (free and not names) or (not free and names),(m,name,'empty/nonempty axiom report mismatch')
 return len(found),sum(bool(x[2]) for x in found)
table={r['module']:r for r in csv.DictReader((D/'SOURCE-OBJECT-RECEIPTS.tsv').open(),delimiter='\t')}
assert set(table)==set(modules)
total=0;free=0;missing=[]
for kind,m in rows:
 r=table[m]
 assert r['kind']==kind and r['source_sha256']==hashlib.sha256((B/(m+'.lean')).read_bytes()).hexdigest()
 assert int(r['printed_checkpoints'])==len(expected[m])
 if mode=='fresh':
  n,k=audit(m,B/'logs'/(m+'.log'),B/'logs'/(m+'.exit'))
 elif r['second_receipt_label']=='PENDING':
  raise AssertionError('Unexpected pending module in public companion: '+m)
  n,k=audit(m,D/'receipts'/f'{m}.author.log',D/'receipts'/f'{m}.author.exit')
  missing.append(m)
 else:
  assert r['first_object_sha256']==r['matched_object_sha256']
  k1,k2=r['first_receipt_label'],r['second_receipt_label']
  audit(m,D/'receipts'/f'{m}.{k1}.log',D/'receipts'/f'{m}.{k1}.exit')
  n,k=audit(m,D/'receipts'/f'{m}.{k2}.log',D/'receipts'/f'{m}.{k2}.exit')
  if kind!='unified':
   assert (D/'receipts'/f'{m}.{k1}.log').read_bytes()==(D/'receipts'/f'{m}.{k2}.log').read_bytes(),m
 total+=n;free+=k
assert total==508
if missing:
 print(f'PENDING {missing}: 508 retained reports include author-only final; no release.')
else:
 print(f'PASS 53 modules / 508 expected axiom reports ({total-free} standard-dependent, {free} axiom-free).')
 print('Fresh compiler output verified.' if mode=='fresh' else 'Retained strict receipt/source audit only; no new Lean compile.')
