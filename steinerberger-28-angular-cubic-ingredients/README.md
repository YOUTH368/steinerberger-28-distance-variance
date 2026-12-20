# Steinerberger §28: cubic-order angular ingredients

These Lean files concern the angular mean, not the variance of the full
finite-dimensional shell or the expansion after optimizing its radii. The
source is [Steinerberger's problem on distance variance](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30).

- AngularCubic.lean proves a one-sided eighth-order error bound for the
  average of sqrt(1+x) and sqrt(1−x). It integrates the bound for a symmetric
  probability law on [−1,1], given its even moments through degree eight.
  For the specified moment sequence, the cubic-order polynomial for the
  mean of sqrt(1−BC) is an upper bound, with excess no larger than
  105 B^8/[4 d(d+2)(d+4)(d+6)].
- HeightMoments.lean proves the eighth moment of the normalized weighted
  interval law. This is a calculation for its stated density, not itself
  a proof that the dot product of two independent sphere samples has the
  supplied four moments. The earlier angular package contains that
  identification through degree six.

This complements the already published exact angular-factor second-order
estimate and scalar minimization. It does not claim the cubic-order optimized
shell variance. For comparison with prior work, [Lavault's December 2026
preprint](https://hexagonmath.org/2612.04687v1) gives the high-dimensional
quadratic coefficient for fixed bounded radial profiles.

## Replay

Use the Lean 4.33.1 toolchain and pinned Mathlib revision in this directory.
Run lake update, then lake exe cache get, then sh replay.sh.
The exact proof files can also be replayed with their standard pinned
Mathlib and dependency caches alone; no project oleans are required.

Lean source: MIT. Expository text: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
AI was used in the mathematical exploration and formalization.
