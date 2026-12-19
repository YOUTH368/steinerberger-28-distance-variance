<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: a strict Hausdorff-local minimum at the ball

In every positive finite-dimensional real inner-product space, every
ball is a strict local minimizer of the variance of the distance between
two independent uniform points, among compact convex sets of the same
volume in a sufficiently small Hausdorff neighborhood. Translated
balls of the same radius are the only equality cases there.

More precisely, in each such space there exists `ε > 0` such that
for every center `z` and radius `r > 0`, a compact convex competitor of
the same volume with Hausdorff distance less than `r ε` from the
closed ball has strictly larger variance unless it is itself a ball of
radius `r`. [The complete Lean file](Stein28HausdorffLocalAllRadii.lean)
contains both `Stein28Hausdorff.strict_hausdorff_local_ball_variance`
and `Stein28Hausdorff.strict_hausdorff_local_ball_variance_all_radii`.

The proof converts Hausdorff proximity into concentric inner and outer
bounds, using the nearest point in the convex competitor to prove the
inner inclusion. The inner ball's first moment vanishes; integrating
over the remainder bounds the displacement of the centroid. After
centering, the two concentric bounds imply the hypotheses of the
[thin-annulus variance theorem](../steinerberger-28-local-annulus/).
Translation preserves both pair-distance moments. A support calculation
for the uniform measures identifies literal equality of compact convex
sets, not merely equality almost everywhere. The all-radii result
pushes the uniform laws through the centering and scaling map; the two
moments give a net squared-radius factor in the variance.

This gives a strict local minimum, not a global minimizer in the convex
class, an explicit optimal neighborhood size, or a numerical value of
the convex infimum. The unrestricted optimizer in dimensions at least
five is still a hollow shell. See [the original problem](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30)
and the [project index](../README.md).

## Reproduce

Use Lean `v4.33.1` and Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root:

```sh
(cd steinerberger-28-positive-hole && lake update && lake exe cache get)
sh steinerberger-28-hausdorff-local/replay.sh
```

The replay verifies the source hashes and rebuilds the three local
dependencies in a new directory before checking the exact source with
warnings treated as errors. The endpoints use only
`propext`, `Classical.choice`, and `Quot.sound`.

Lean code: [MIT](LICENSE). Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
AI assistance was used. No priority claim is made.
