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

[CanonicalBallCapped.lean](CanonicalBallCapped.lean) is the
proved bridge from the canonical closed unit-ball probability to
the existing centered capped law used in the distance-variance
development. It identifies the existing unit-ball law with this
canonical law and proves positive dilations are probabilities with
finite first/second moments, centered and invariant under orthogonal
maps. All eleven checkpoints passed author and independent strict
exact Lean replay. Its shared prior BandBase and GeFiveAll source
files are reconstructed by the replay script; the separate closure
hash manifest checks exact dependency bytes. This helper embeds the
canonical ball definition and is compiled independently from the
other standalone ball or star-body modules.

[MixtureJensenScalar.lean](MixtureJensenScalar.lean) checks the
scalar Jensen inequality for the nonnegative squared radial factor
and the strict and non-strict fixed-second-moment variance
comparison from an assumed distance-mean deficit inequality.
All three checkpoints passed independent exact strict replay.
These elementary statements are used to isolate the actual
potential concavity and strict negative-type geometry in the
full comparison.

## Finite-volume convex geometry transport (conditional)

[ConvexLightTransport.lean](ConvexLightTransport.lean) proves all
geometric reduction steps needed to upgrade the centered, closed
star-shaped unit-ball comparison to an arbitrary convex region
of positive finite ambient volume, in dimension at least four.
It proves such a convex region is bounded, uses the null convex
frontier to replace it by its closure, locates the centroid,
transports normalized volume and the pair-distance variance by
an affine similarity, and proves equal-volume and almost-everywhere
rigidity for the pulled-back ball. The top theorem explicitly
assumes the proposition CenteredStarComparison E. Without that
premise discharged, it does not prove the actual convex optimum.
Seventeen named endpoints passed author and independent strict
exact Lean replay. The local pairDistanceVariance definition is
the same product-integral expression as the prior original
definition; final integration must use the exact bridge.
This standalone source also embeds canonical ball definitions:
compile independently, not together with duplicate declarations.

[RadialPotentialComparison.lean](RadialPotentialComparison.lean)
proves the actual cross integral comparison for any continuous radial
test with concavity as a function of squared radius, under the actual
norm-product representation and matching dilation. It then establishes
weak and strict centered variance-objective inequalities from the
stated self/cross negative-type inequalities. The actual distance
potential and its negative-type properties are supplied in the separate
final specialization, not assumed to have been proved internally here.
The two named checkpoints passed exact author and independent strict
Lean replay; the abstract scalar and measure-theory dependencies are
the independently verified preceding files.

## Actual geometric wiring (conditional specialization)

[ConvexActualWiringConditional.lean](ConvexActualWiringConditional.lean)
is a deduplicated self-contained development of the geometry, probability
and normalization layers. It proves the centered closed-star comparison
against an actual equal-volume ball, including equality of normalized
laws in the equality case, conditional on the explicit
ActualRadiusComparison E proposition and positivity of the genuine
reference-ball variance. Its output fills CenteredStarComparison E
and the earlier arbitrary finite-volume convex transport.

Both conditions are stated rather than silently assumed as new
axioms. The actual distance-potential specialization discharging the
interface is a separate final step. This source alone is not an
unconditional proof of the convex-class optimum. All forty-five
checkpoints passed exact author and independent strict Lean replay,
standard axioms only. The combined file has a single canonical ball
definition and other independently verified geometry ingredients;
compile separately from the standalone sources with duplicate
declaration names.

## Unconditional convex-class global optimum (d ≥ 4)

**[ConvexUnconditionalIntegrated.lean](ConvexUnconditionalIntegrated.lean)** is
the end-to-end actual theorem, with entry point
ConvexDistancePolar.actual_convex_finiteVolume_variance_ge_centroid_ball.
For every finite-dimensional real inner-product space of dimension d≥4
and every convex subset K of positive finite ambient Lebesgue volume,
let a be the centroid under the actual normalized volume law. Then
there exists t>0 with volume(closedBall a t)=volume(K), and the actual
pair-distance variance of the uniform law on the closed ball is at
most the actual variance for K. Equality implies K agrees with this
ball up to a Lebesgue-null set. No boundedness, closedness or original
Borel measurability hypothesis is inserted: boundedness is proved and
the original set is replaced by its closure modulo null sets.
The dimension 1–3 results are in the separate earlier unrestricted
packages; this exact new endpoint is d≥4.

The proof constructs the actual positive squared-radius probability
mixture, obtains the inverse moment cap, compares actual radial
distance potentials via Jensen and the prior strict negative-type
distance-mean identity, matches second moments and the volume scale,
uses positivity of the genuine unit-ball variance for rigidity, and
transports by centering and a common scale back to the original K.
It uses the original VarianceCut.pairDistanceVariance definition,
with no free comparison or positivity premise. It does not assert
that the ball minimizes among arbitrary nonconvex regions; in d≥5
positive-hole shells beat it. This is precisely the convex-class
global optimum and uniqueness-up-to-null-sets assertion.

The exact integrated source contains 49 printed checkpoints.
Author and independent strict exact Lean replay both exited successfully; all 49 printed checkpoints use only propext, Classical.choice and Quot.sound. No additional axiom or sorryAx is reported.

The integrated file is self-contained for the new geometry/wiring
declarations and imports the independently verified RadialPotentialComparison
and original BandBase and GeFiveAll closure. Do not co-import it
with the standalone geometry files carrying the same names. The
included replay script reconstructs the shared original geometry
from hashed exact source and compiles this file independently.

The standalone [ActualRadialComparisonShort.lean](ActualRadialComparisonShort.lean)
also independently checks the actual radial-law variance comparison and
its equality rigidity from the explicit radial-law/moment data, using
the original distance-potential and strict negative-type results.
It is embedded unchanged in the integrated theorem and is replayed
separately, rather than co-imported with the integrated source.
