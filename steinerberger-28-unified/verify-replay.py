#!/usr/bin/env python3
"""Check the exact source graph and Lean axiom-checkpoint receipts.

This script validates output, not Lean proofs. The proof compilation is
performed by replay.sh; the dry-run checks source/retained receipts only.
"""
from pathlib import Path
import argparse
import csv
import hashlib
import re
import sys

if not __debug__:
    raise SystemExit("Do not run this verifier with Python -O or PYTHONOPTIMIZE")
D=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--logs',type=Path,help='fresh compilation log/exit directory (default: retained receipts)')
p.add_argument('--source-only',action='store_true')
opts=p.parse_args()
modules=(D/'modules.txt').read_text().splitlines()
assert len(modules)==len(set(modules))==96,'Expected 96 exact unique modules.'
assert set(modules)=={s.stem for s in (D/'source').glob('*.lean')},'Module inventory mismatch.'
assert modules[-1]=='CanonicalAllDimensionsWithDomain'
source=lambda m:(D/'source'/(m+'.lean')).read_text()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
external_prefixes=('Mathlib','Lean','Batteries','Aesop','Qq','Init','Std','ProofWidgets')
seen=set()
expected={}
for m in modules:
    for dep in (v for line in re.findall(r'^import\s+([^\n]+)',source(m),re.M) for v in line.split()):
        assert dep.startswith(external_prefixes) or dep in seen,(m,'missing or out-of-order project import',dep)
    seen.add(m)
    expected[m]=re.findall(r'^\s*#print axioms\s+([^\s]+)',source(m),re.M)
assert sum(map(len,expected.values()))==740,'Expected 740 source axiom-print directives.'
print('96-module exact serial source graph; 740 axiom-print directives.')
if opts.source_only:
    sys.exit(0)
pattern=re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",re.M)
standard={'propext','Classical.choice','Quot.sound'}
rows={}
if not opts.logs:
    rows={r['module']:r for r in csv.DictReader((D/'PREREQUISITE-VERIFICATION.tsv').open(),delimiter='\t')}
    assert set(rows)==set(modules[:-1])
    for m,r in rows.items():
        assert r['source_sha256']==sha(D/'source'/(m+'.lean')),(m,'source hash mismatch')
        assert re.fullmatch(r'[0-9a-f]{64}',r['accepted_object_sha256'])
        assert r['accepted_object_sha256']==r['matched_independent_object_sha256'],(m,'matched checkpoint object mismatch')
def audit(m,log,receipt,progress_ok=False):
    assert log.is_file(),(m,'missing log')
    s=log.read_text()
    assert not re.search(r'\b(?:error:|warning:|sorryAx)\b',s),(m,'unexpected diagnostic')
    assert receipt.is_file(),(m,'missing exit or historical strict progress')
    rc=receipt.read_text().strip()
    assert rc=='0' or (progress_ok and re.match(r'^(PASS|REUSED) '+re.escape(m)+r'\s',rc)),(m,'nonzero/unrecorded exit',rc)
    found=pattern.findall(s)
    assert len(re.findall(r"depends on axioms:|does not depend on any axioms",s))==len(found),(m,"malformed extra axiom report")
    assert len(found)==len(expected[m]),(m,'axiom-print count mismatch',len(found),len(expected[m]))
    for name,(actual,axioms) in zip(expected[m],found):
        assert actual==name or actual.endswith('.'+name),(m,'axiom-print theorem name mismatch',name,actual)
        unexpected={a.strip() for a in axioms.split(',') if a.strip()}-standard
        assert not unexpected,(m,actual,'unexpected axioms',unexpected)
    return len(found)
total=0
for m in modules:
    if opts.logs:
        total+=audit(m,opts.logs/(m+'.log'),opts.logs/(m+'.exit'))
    elif m in rows:
        r=rows[m]
        total+=audit(m,D/r['strict_log'],D/r['strict_exit_or_progress'],True)
        assert int(r['printed_axiom_checkpoints'])==len(expected[m]),(m,'retained count mismatch')
        # Independently preserved logs are checked where present; some historical
        # checkpoint artifacts carry the strict log but no standalone exit file.
        if r['independent_log_if_retained']!='-':
            nlog=D/r['independent_log_if_retained']
            nrec=D/r['independent_exit_if_retained'] if r['independent_exit_if_retained']!='-' else D/r['strict_exit_or_progress']
            audit(m,nlog,nrec,True)
    else:
        final_log=D/'endpoint-final-neutral.log'
        final_exit=D/'endpoint-final-neutral.exit'
        if not final_log.is_file():
            final_log=D/'endpoint-initial-neutral.log'
            final_exit=D/'endpoint-initial-neutral.exit'
        audit(m,D/'author.log',D/'author.exit')
        total+=audit(m,final_log,final_exit)
assert total==740
print('Verified all 740 expected printed checkpoints: axiom-free or only standard propext, Classical.choice, Quot.sound.')
print('Fresh replay receipts checked.' if opts.logs else 'Retained receipt audit only; no new Lean compilation.')
