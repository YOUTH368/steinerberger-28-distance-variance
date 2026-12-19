<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: quantitative interval stability on the line

For a region of length (a>0), let (Q) be the quantile of its uniform law, let (m) be its mean, and use the same uniform rank (U) to couple (Q(U)) to the uniform interval of length (a) centered at (m). Put (g(U)=Q(U)-m-a(U-1/2)). If the law has finite second moment, then
[
operatorname{Var}(|X-Y|) gerac{a^2}{18}+rac{a}{3}mathbb E|g(U)|+rac23mathbb E[g(U)^2],
]
for independent uniform (X,Y). The bound also holds for any probability law with density at most (1/a) and finite second moment.

The finite-moment theorem quantifies the distance from the best interval using an explicit coupling. The Lean statement uses the coupling integrals, not definitions of Wasserstein distances. It does not claim a higher-dimensional result or a new convex-class optimum.

The residual (g) is nondecreasing and centered. With (W=mathbb E[(2U-1)g(U)]) and (V=mathbb E[g(U)^2]), the exact variance deficit is ((2a/3)W+2V-4W^2). The previously checked rank inequality bounds (W^2) by (V/3). Conditional Jensen and the Gini mean-difference identity give (mathbb E|g(U)|le 2W), supplying the additional linear term.

## A sharp linear coefficient

For the two intervals obtained by opening a gap of width \(2h\) at
the center of an interval of length \(a\), the monotone rank coupling
has mean absolute displacement \(h\), and the variance excess is
\(ah/3+h^2\). Thus for this rank coupling the universal linear
coefficient \(a/3\) cannot be increased, even if the quadratic term
is omitted. The code verifies the rank calculation and separately
identifies the rank law with the uniform law on the two intervals.
It does not claim the quadratic coefficient is optimal in Lean.

## Lean and strict replay

- `DistanceVarianceGini.line_uniform_rank_transport`: uniform law of a fixed-length region.
- `DistanceVarianceGini.lineVariance_cap_rank_transport`: general capped law.
- `DistanceVarianceGini.rankVariance_exact_deficit`: exact identity in ranks.
- `DistanceVarianceGini.linear_rank_coefficient_sharp`: sharp linear coefficient, in rank variables.
- `DistanceVarianceGini.twoInterval_region_exact`: exact variance of the explicit two-interval witness.

With Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, run `lake update`, `lake exe cache get`, then `sh replay.sh` from this directory. This checks the six exact source files, compiles them into an empty temporary directory with warnings treated as errors, and prints axiom dependencies. All named statements use only `propext`, `Classical.choice`, and `Quot.sound`.

[Original problem, §28](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30) · [Previous sharp interval theorem](../steinerberger-28-shell/) · [Main index](../). AI assistance was used. No priority claim.

Lean code: [MIT](LICENSE). This text: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
