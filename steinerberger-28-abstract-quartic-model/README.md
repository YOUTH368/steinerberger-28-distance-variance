# Fourth-order angular–radial probability model

This package formalizes the complete fourth-order mean and variance
expansions of the abstract angular–radial probability model used in the
distance-variance problem in Steinerberger's open-problem collection.
It extends the previously checked analytic ingredients in
[steinerberger-28-angular-quartic-ingredients](../steinerberger-28-angular-quartic-ingredients).
It is a separate module closure with no geometric shell imports.

## Mathematical scope

Let \(d\ge 1\), \(t=1/d\). The angular law \(\mu\) is a probability
measure on \([-1,1]\), invariant under sign reversal, with the specified
even moments
\[
\mathbb E_\mu C^{2k}=\frac{(2k-1)!!}{d(d+2)\cdots(d+2k-2)},
\qquad k=1,2,3,4,5.
\]
The radial law \(\nu\) is a probability measure and \(L\) a measurable,
nonnegative radial log variable with integrable powers and \(J_k=\mathbb E_\nu L^k\le k!\).
The normalized abstract kernel is
\[
K(a,b)=\sqrt{\frac{e^{-2a}+e^{-2b}}2}
       \int \sqrt{1-\operatorname{sech}(b-a)c}\,d\mu(c).
\]
The integrated theorems assume that \(K(tL_1,tL_2)\) is integrable under
the product radial law. Define \(M=\mathbb E K(tL_1,tL_2)\) and
\(S=\mathbb E e^{-2tL}\). The normalized variance in this model is
\(2S-2M^2\).

The main formal endpoints are listed below; see [ENDPOINTS.md](ENDPOINTS.md) for the exact Lean theorem names.

- [ShellFourthAngularTaylor.lean](ShellFourthAngularTaylor.lean):
  pure rational angular Taylor factor and controlled angular polynomial.
- [ShellFourthAbstractPointwise.lean](ShellFourthAbstractPointwise.lean):
  the small-box fourth-order kernel estimate, including exact
  angular-moment and radial-polynomial truncation.
- [ShellFourthAbstractGlobal.lean](ShellFourthAbstractGlobal.lean):
  uniform pointwise error at most \(1160 B^5t^5\) for \(B\ge1\),
  \(0\le a,b\le Bt\), without a small-log cutoff.
- [ShellLogSumMomentsGeneric.lean](ShellLogSumMomentsGeneric.lean) and
  [ShellLogSumFifthResidual.lean](ShellLogSumFifthResidual.lean):
  factorial-moment comparison and integrated fifth-log-power bound.
  In particular,
  \(\mathbb E(1+L_1+L_2)^5\le 1631\).
- [ShellFourthAbstractMeanRefined.lean](ShellFourthAbstractMeanRefined.lean):
  complete fourth-order abstract mean polynomial with absolute
  residual at most \(1{,}891{,}960t^5\).
- [ShellFourthAbstractVariance.lean](ShellFourthAbstractVariance.lean):
  abstract exponential second moment with fourth-order error at most
  \(32t^5\), and normalized variance through fourth order with
  absolute error at most
  \(44(1{,}891{,}960+132)^2t^5\).
- [ShellFourthRadiusBoundGeneric.lean](ShellFourthRadiusBoundGeneric.lean)
  and [ShellFourthAbstractUnscaledVariance.lean](ShellFourthAbstractUnscaledVariance.lean):
  radius rescaling by \(\exp(2tA)\) on \(0\le A\le U\), \(2tU\le1\),
  with explicit fourth-order unscaled polynomial and residual at most
  \(20K^4t^5\), where \(K=44(1{,}891{,}960+132)^2+48U^4+U+100\).
  These do not assert that an arbitrary geometry realizes
  the abstract probability model.
- [ShellFourthRootScalar.lean](ShellFourthRootScalar.lean):
  exact logarithmic radial moment recurrence and fixed-root quartic
  coefficient at the positive solution \(r\coth r=3/2\).
- [ShellRadialLogMomentsAllScalar.lean](ShellRadialLogMomentsAllScalar.lean):
  exact scalar radial moments for \(u\ge0\), including the ball
  endpoint \(J_k(0)=k!\), their factorial bounds and integrability,
  the evaluated scalar radial exponential integral, and its
  fourth-order residual.

**Scope limitation.** The probability-model mean and variance theorems
are complete under their explicit hypotheses; they are **not** a
machine verification of the geometric identification with actual
pairwise distances of every Euclidean shell. In particular, the
full actual all-shell fourth-order mean/variance and the absolute
optimal fourth-order coefficient are not claimed by this package.
The scalar radial formula and the abstract angular moment law are
not substitutes for an actual spherical-moment and kernel-identification
proof. The constants are explicit, not asserted optimal.

## Verification and replay

This package uses Lean 4.33.1 and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.
Every new source has an author strict pass and printed endpoint axioms
only propext, Classical.choice, and Quot.sound.
All eleven new Lean source files passed author and separately
conducted independent strict checks. For the new abstract mean,
variance and radius-rescaling chain, the independently produced
compiled artefacts were byte-identical to the corresponding author
artefacts. The checks used exact previously verified dependencies
where appropriate; this is not a claim of one cold-start build of
the complete 21-module closure.

The source manifest SHA256SUMS covers this folder; the ordered
CLOSURE_SHA256SUMS pins the complete 21-module source import
closure. Ten unchanged prerequisites are copied from the exact sibling
paths listed in PREREQUISITES. The replay script builds fresh
.olean files in a temporary directory, in topological order,
with -j1 -DElab.async=false -DwarningAsError=true.
Prepare the pinned dependencies with lake update,
lake exe cache get, then run sh replay.sh. Alternatively,
set LEAN_BIN and LEAN_DEP_PATH to the pinned installed
toolchain and dependency paths. PREREQ_ROOT defaults to the
repository parent, and can point to a checked-out repository copy
when replaying a detached stage.

Exposition CC BY 4.0; Lean code MIT. The results and review are
AI-assisted; independent Lean replay is not human peer review.
