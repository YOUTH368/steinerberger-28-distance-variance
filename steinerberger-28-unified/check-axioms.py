#!/usr/bin/env python3
"""Validate a complete, successful unified replay log (MODULE markers emitted by replay.sh).
Does not execute Lean, certify log provenance, or replace replay exit-status checks.
Usage: python3 check-axioms.py REPLAY.log [PACKAGE_DIRECTORY]
"""
from pathlib import Path
import re, sys
if not __debug__:
    raise SystemExit('Do not run this verifier with Python -O or PYTHONOPTIMIZE')
if len(sys.argv) not in (2,3):
    raise SystemExit("Usage: check-axioms.py REPLAY.log [PACKAGE_DIRECTORY]")
package=Path(sys.argv[2]) if len(sys.argv)==3 else Path(__file__).resolve().parent
modules=(package/'modules.txt').read_text().splitlines()
assert modules and len(modules)==len(set(modules)), "Invalid module order"
text=Path(sys.argv[1]).read_text()
# Keep module markers and preserve report order, including line-wrapped axiom lists.
parts=re.split(r'(?m)^MODULE ([A-Za-z0-9_]+)[ \t]*\r?$',text)
assert len(parts)==1+2*len(modules), f"Expected {len(modules)} module markers, got {(len(parts)-1)//2}"
actual=parts[1::2]
assert actual==modules, f"Wrong/missing/duplicate module order: {actual}"
standard={'propext','Classical.choice','Quot.sound'}
report=re.compile(r"(?m)^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))[ \t]*\r?$")
diagnostic=re.compile(r'(?mi)^(?:error:|warning:|[^\n]+:\d+:\d+: (?:error|warning):)|\bdeclaration uses .sorry.')
counts=[0,0]
for m,log in zip(modules,parts[2::2]):
    source=(package/'source'/f'{m}.lean').read_text()
    expected=re.findall(r'(?m)^\s*#print axioms\s+(\S+)',source)
    assert not diagnostic.search(log), f"{m}: warning/error or sorry diagnostic"
    found=report.findall(log)
    assert len(found)==len(expected), f"{m}: expected {len(expected)} axiom reports, got {len(found)}"
    # Also reject malformed report text rather than silently skipping it.
    assert len(re.findall(r'depends on axioms:|does not depend on any axioms',log))==len(found), f"{m}: malformed extra axiom report"
    for want,(name,axioms,free) in zip(expected,found):
        want=want.removeprefix('_root_.')
        assert name==want or name.endswith('.'+want), f"{m}: expected report for {want}, got {name}"
        names=set(filter(None,re.split(r'[,\s]+',axioms)))
        assert names<=standard, f"{m}.{name}: unexpected axioms {sorted(names-standard)}"
        if free:
            assert not names
            counts[1]+=1
        else:
            # Lean prints the no-axioms message separately, not an empty list.
            assert names, f"{m}.{name}: malformed empty axiom list"
            counts[0]+=1
    print(f'{m}\t{len(found)}\tSTANDARD ONLY')
total=sum(counts)
assert total==740, f"Expected exact 96-source closure checkpoint total 740, got {total}"
print(f'PASS {len(modules)} modules, {total} axiom reports: {counts[0]} standard-dependent and {counts[1]} axiom-free')
