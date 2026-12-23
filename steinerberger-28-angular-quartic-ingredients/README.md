# Fourth-order shell variance: verified analytic ingredients

This package isolates fourth-order expansion ingredients for the
distance-variance problem in Steinerberger's open-problem collection.
It supplements, but does not replace, the previously published
actual third-order minimizing-shell results in
[steinerberger-28-angular-cubic-actual](../steinerberger-28-angular-cubic-actual).

The scalar radial exp/sqrt(cosh) Taylor error, integrated exponential
remainder, explicit coefficient algebra, relative fourth-order gain
algebra, abstract symmetric angular moment remainder through order
ten, and product-probability integration and residual-transfer
lemmas have individually passed strict Lean checks. The conditional
transfer modules give precise finite-order error propagation from
assumed moment expansions to a variance expansion and from a
fifth-order residual to a fourth-order coefficient limit.

In particular:
- [ShellFourthRadialTaylor.lean](ShellFourthRadialTaylor.lean) proves
  the pure radial polynomial and a controlled fourth-order Taylor remainder.
- [ShellFourthCoefficientAlgebra.lean](ShellFourthCoefficientAlgebra.lean)
  supplies exact algebraic coefficients including the ball and fixed
  root expressions, with the stated moment identities as assumptions.
- [AngularQuarticMoments.lean](AngularQuarticMoments.lean) works for a
  symmetric probability distribution with the stated moment identities.
- [ShellFourthMeanGeneric.lean](ShellFourthMeanGeneric.lean),
  [ShellFourthEnvelopeGeneric.lean](ShellFourthEnvelopeGeneric.lean)
  and [ShellFourthSeventhMomentGeneric.lean](ShellFourthSeventhMomentGeneric.lean)
  establish the generic polynomial integral and integrated residual bounds.
- [ShellFourthVarianceErrorTransfer.lean](ShellFourthVarianceErrorTransfer.lean)
  and [ShellFourthScaledLimitGeneric.lean](ShellFourthScaledLimitGeneric.lean)
  implement conditional moment-to-variance and coefficient-limit transfer.

**Scope:** these are analytic and algebraic ingredients, not a machine
verification of the actual all-shell fourth-order mean, fourth-order
actual variance, absolute optimal fourth-order coefficient, or spherical
tenth moment identity. They do not claim a full new solution or a sharp
constant for a residual bound.

## Verification and replay

All ten new Lean source files passed author and separately conducted
independent strict Lean 4.33.1 checks with the pinned Mathlib revision.
The printed endpoint axioms were only propext, Classical.choice and
Quot.sound. The independently rebuilt modules used previously verified
exact dependencies where appropriate; this is not a claim of a single
cold-start build of this full release package. The source manifests
pin both the new files and the two unchanged angular prerequisites.
Use the included replay script from this folder after preparing the
pinned Mathlib dependencies (lake update, lake exe cache get).
Alternatively set LEAN_BIN and LEAN_DEP_PATH to the exact installed
toolchain and pinned dependency path.

Exposition CC BY 4.0; Lean code MIT; AI-assisted mathematics and
independent AI-assisted review, not human peer review.
