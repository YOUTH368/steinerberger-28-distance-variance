<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verified ingredients for the convex-region distance variance problem

This package records machine-checked lemmas toward a global comparison of
distance variance on convex and centroid-star-shaped regions. The full
convex-class optimality/equality theorem is not asserted by these modules
alone.

## Actual cone and polar law

[DirectionRadiusProduct.lean](DirectionRadiusProduct.lean) proves conic
sector homothety, radial cutoff measure and the actual joint direction/radius
law for a normalized restriction of a multiple of Lebesgue volume to the
closed unit ball. Under the explicit probability and origin-null premises,
the joint pushforward of (x / ‖x‖, ‖x‖) is the product of its two
marginals. It does not require a chart or an angular density formula.
All five checkpoints passed independent source-first strict Lean 4.33.1
replay at the pinned Mathlib revision with standard axioms only.

## Replay

From this directory, use the pinned Lean toolchain and Mathlib revision.
Run lake update, lake exe cache get, then sh replay.sh. The
environment variables LEAN_BIN and LEAN_DEP_PATH may instead point
to an already installed copy of the pinned dependencies. The script
verifies the exact source digest, uses a temporary output directory,
and treats warnings as errors.

AI assistance was used. The Lean source is MIT; this explanatory prose
is CC BY 4.0. See the repository research context and licensing guidance.

## Actual normalized radius mixture for closed star bodies

[StarBodyNormalized.lean](StarBodyNormalized.lean) is a self-contained
verified extension of the preceding cone and product laws. For a closed
star-convex subset K of the closed unit ball containing the origin, of
positive normalized ball-volume, it constructs the measurable ray cutoff
ρ, proves the actual restricted-body radius is distributed as ρ times an
independent unit-ball radius under the direction law weighted by ρ^d, and
proves the normalized body and weighted direction laws are probabilities.
It also establishes the inverse-radius moment cap, almost-everywhere
positive cutoff, canonical normalized unit ball, smaller-ball radius
dilation, and actual second-moment factorization. The cap is stated as an
extended integral and the full variance/equality comparison is a separate
step, not proved by this module.

All nineteen displayed checkpoints passed author and independent exact
strict Lean replay, with only the three standard axioms. This module
contains the earlier polar-law proofs rather than importing
DirectionRadiusProduct.lean; the two files are compiled separately and
should not be co-imported under the same declaration namespace.

## Actual squared-scale probability law

[StarBodySquaredScale.lean](StarBodySquaredScale.lean) is the self-contained
extension of StarBodyNormalized. It constructs a real probability ν
of the squared scale s with 0<s≤1 almost everywhere, positive mean
at most 1, integrable s and integrable inverse power s^(-d/2).
For normalized body law α and canonical unit-ball law η, its actual
norm distribution is

    α.map(norm) = (ν.prod η).map((s,x) ↦ sqrt(s) ‖x‖),

and the real inverse moment is bounded by the reciprocal of the
body's fraction of unit-ball volume. All twenty-one checkpoints
passed independent exact strict Lean replay. The subsequent distance-
potential Jensen comparison, convex-class optimum and equality case
are not asserted by this source alone. Like the preceding standalone
normalized source, it embeds the polar-law definitions: compile
separately, do not co-import both under the same namespace.

## Real inverse moment bound and product integration

[InverseMomentCap.lean](InverseMomentCap.lean) proves that for a
probability law of positive squared scales s and any a,k>0,
if s and s^(-a) are integrable and E[s^(-a)]≤k^(-a), then
E[s]≥k. The elementary tangent inequality follows from the logarithmic
and exponential tangent bounds. In the geometric application a=d/2
and k is the squared radius of the ball of matching volume.
[RadialLawFubini.lean](RadialLawFubini.lean) derives actual integrable
radial-test product formulas, including a.e. slice integrability and
the iterated Bochner integral, from an actual norm-product pushforward
law. In particular it factors the second moment into the mean squared
scale and the second moment of the unit-ball reference law.
Both standalone files passed independent exact strict Lean replay
(five named checkpoints, standard axioms only). These are ingredients,
not the final convex-class comparison.

[RelativeVolume.lean](RelativeVolume.lean) independently verifies finite
first and second moments for a probability restriction supported in the
unit ball, and the scalar matching-volume identities for k=v^(2/d)
(v,d>0): k>0, k^(-d/2)=1/v and (sqrt k)^d=v. Two standard-axiom
checkpoints, author and independent strict replay.

[CanonicalBallAux.lean](CanonicalBallAux.lean) checks the canonical
normalized unit-ball probability, the actual ambient-volume normalization
of restricted laws and dilated balls, orthogonal invariance, zero
centroid, and finite second moment. Seven standard-axiom checkpoints
passed exact author and independent strict replay. It embeds the
canonical unit-ball definition present in the star-body package:
compile it independently, rather than co-importing duplicate
declarations.
