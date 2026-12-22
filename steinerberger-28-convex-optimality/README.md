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
