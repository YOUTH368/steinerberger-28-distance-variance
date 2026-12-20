# Steinerberger §28: scalar coefficient for the large-dimension expansion

This auxiliary package concerns the scalar minimization, not a new theorem
identifying a shell optimizer in finite dimension or an end-to-end Lean proof
of the large-dimension expansion. The source question is [Problem 28 of
Stefan Steinerberger's Some Open Problems](https://faculty.washington.edu/steinerb/openproblems.pdf).

For L > 0, set w = exp(−L) and
F(L) = −L²w/(1−w)² + Lw/(1−w) − log(1−w).
If X has density exp(−x)/(1−w) on [0,L], this is
Var(X) − E(X) − log(1−w). The density-to-formula calculation motivates
the definition; the integration identities themselves are not formalized here.

Lean proves that g(L) = 1+w−3(1−w)/L has derivative at least w/2
for L > 0, and that F has a unique strict minimum at its zero r in (1,3).
It also proves the uniform scalar stability bound

    F(y) − F(r) ≥ exp(−6) (y−r)²/4   for y ∈ [1,3].

The main conclusions are ShellScalar.strict_minimum and
ShellScalar.F_quadratic_gap. This is a statement about the finite-L
coefficient, not a formal result about radius convergence or the ball limit.

## Replay

Use Lean 4.33.1 and the Mathlib revision pinned in the lakefile:

    lake update
    lake exe cache get
    sh replay.sh

The frozen source was checked in independent strict Lean runs using the
ordinary dependency caches only, with no project oleans. The uniqueness and
stability proofs use only propext, Classical.choice, and Quot.sound.
This is a formal replay and scope check, not journal peer review.

Lean source: MIT. Expository text: CC BY 4.0. AI was used in the
mathematical work and formalization.

CC BY 4.0 text license: https://creativecommons.org/licenses/by/4.0/
