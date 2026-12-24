<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Sharp scalar cone calibration for convex distance-variance stability

This is an analytic ingredient for [Steinerberger's distance-variance problem,
March 31, 2026, §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30)
(numbered §31 in the newer edition). It is not the full geometric
sharp-local-constant theorem.

For every integer k≥0, set m=k+1 and b=(m+3)/(m+1). For any continuous
concave real profile z on [0,1] with z(0)=1, the exact sharp inequality is

    integral_0^1 (z(t)+b t²)^2 t^k dt ≥
    8 / [(k+1)(k+2)^2(k+3)(k+5)].

The affine profile z(t)=1−(1+b)t is admissible and attains equality.
The proof calibrates with g(t)=(1−t)(1−bt), splitting at 1/b and using
the exact zero moment of g(t)t^(k+1). It also gives the actual
weighted L² remainder for every continuous concave deviation f
satisfying f(0)=0, for a continuous nonnegative weight w and the
stated sign/orthogonality hypotheses:

    integral g²w + integral f²w ≤ integral (g+f)²w.

The generic remainder is a separate independently verified source;
it does not assert uniqueness when w vanishes, nor does it include
the geometric blow-up and asymptotic normalization.

## Exact verification

- [ConeCalibrationSharpAllNarrow.lean](ConeCalibrationSharpAllNarrow.lean)
  gives the exact evaluated integrals, sharp profile bound and
  explicit attaining affine profile. SHA-256 1b75d3eadc815f0474241ec885b42f7362a853213f699cf08c6145879a7a5b7b.
  Strict author and independent source-first fresh replay passed:
  exit 0, all 13 printed endpoints only standard axioms
  propext, Classical.choice, Quot.sound.
- [ConeCalibrationRemainderNarrow.lean](ConeCalibrationRemainderNarrow.lean)
  gives the actual weighted integral quadratic remainder.
  SHA-256 b9ac8213da245f2adbb753e8c25c17973b44858cc3682ae65efb28115351941e.
  Strict author and independent exact fresh replay passed:
  exit 0, all 5 printed endpoints only the same standard axioms.

These are standalone joined sources importing only pinned Mathlib
components. Run independently, not in one module namespace. Lean
4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
From this folder, after `lake update` and `lake exe cache get`,
run `sh replay.sh`. Logs contain the printed endpoint checks.
The independent review assessed the mathematical hypotheses and explicitly
distinguished the scalar result from the geometric theorem. AI assistance
was used. Lean source MIT; proof prose CC BY 4.0. No priority claim.

## Actual normalized profile remainder and unique minimizer

[ConeCalibrationProfileRigidity.lean](ConeCalibrationProfileRigidity.lean)
combines the exact weighted residual comparison with the evaluated
constant. The energy excess controls the integral of the squared difference
between z and the attaining affine profile, with weight t^k. Equality
forces z(t)=1−(1+b)t everywhere on [0,1], including both endpoints,
for every continuous concave normalized z. Strict author and independent
exact replay both exited 0, all 16 checkpoints only standard axioms.
SHA-256 8be36f32268ec85018648f26974e7c9bf7fee606a3366caeb652327be298e9b5.
It remains a scalar rigidity theorem, not a full geometric blow-up theorem.
