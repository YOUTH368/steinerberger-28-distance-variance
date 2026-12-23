# Actual global attained shell infimum — fourth-order coefficient, strict author and independent verified

The actual normalized global minimum at each sufficiently large dimension
is attained by a positive-hole shell, by the prior independently checked
Borel optimality theorem. This wrapper transfers the independently checked
actual minimizing-shell sequence fourth-order limit to the attained global
normalized shell infimum, with explicit closed first three terms and
optimized fourth coefficient.

Strict author exact source
6a275b9d7c346e193e6a27f40bd32bafa26c2d444c6d8b9094ca8cab6c245975
passed strict Lean 4.33.1 exit0 at 2026-12-23 17:49 Beijing time, only
standard axioms. Named artifact SHA-256
ac8f0a052fa4208deb7346d73f51532867e5ffa0b525cb7a6a3b78fdd7200fc5.
A first independent attempt on 2026-12-23 at 17:50–17:57 Beijing time timed out. A subsequent separate independent exact-source strict replay passed (exit 0) at 18:14:50 Beijing time (10:14:50 UTC), with only propext, Classical.choice, and Quot.sound at the final checkpoint. The named compiled artifact was byte-identical to the author artifact above. The replay audited the exact 88-source dependency map and reused previously independently verified prerequisite artifacts; this was not a fresh cold build of the entire closure. Imports the prior dual source ShellFourthActualAbsoluteJoined
and the exact prior actual Borel attainment and third root coefficient
identity. No unchecked S4 split dependency.

Manifests pin 88 source modules: 84 exact prior public sibling sources,
three generated canonical geometry sources, one new local wrapper.

The explicit limit is the optimal absolute fourth coefficient after
subtracting d⁻¹/2, d⁻² times r²−H−5/16, and d⁻³ times
H²−2Hr²+5H/8−15r²/4+455/64, where d=n+1,
r>0 solves r coth(r)=3/2 and H=log(2 sinh r). The fourth coefficient
is fourthOptimizedCoefficient r, as in the prior independently checked
actual minimizing sequence theorem. The positive critical root existence
is a separately verified theorem. The source proves the attained
normalized global shell infimum limit, not a direct arbitrary-volume
remainder estimate (the latter is a separate wrapper).
