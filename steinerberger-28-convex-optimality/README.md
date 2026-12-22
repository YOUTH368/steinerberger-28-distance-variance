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
