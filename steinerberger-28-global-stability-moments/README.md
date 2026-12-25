<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Weak-moment bridges for fixed-volume optimizer stability

These two modules provide rigorously verified ingredients for global minimizing-sequence stability. For weakly convergent probabilities with continuous real test f, common bound on the square integrals (including the limit), and integrability of the squares, the real integral of f converges. For centered Hilbert-space probability laws under those norm-square hypotheses, the limiting law remains centered.

The second module proves that actual independent-pair mean distances converge under the same norm-square bounds and weak probability convergence. A separate exact scalar bridge gives second-moment convergence from convergence of both the cost and pair mean, when the identity cost = 2·second-moment − pair-mean² holds on the sequence and limit. A centered law whose translate is also centered necessarily has zero translation.

These are general analytic bridges, **not** a completed global shell stability or Wasserstein-2 convergence theorem for the original fixed-volume distance-variance problem. The actual application requires the compact extraction, attainment and optimizer identification, and additional comparison with the fixed minimizing shape.

Exact source-first independent replay of both modules (five printed standard-axiom endpoints). See the neutral logs. Lean 4.33.1 and pinned Mathlib; run `lake update && lake exe cache get && sh replay.sh`. Proof prose CC BY 4.0; code MIT. AI assistance was used.


**Weighted symmetric difference and actual transport couplings (R44).** [WeightedSymmDiff.lean](WeightedSymmDiff.lean) proves weighted symmetric-difference convergence from ordinary symmetric-difference mass convergence and convergence of weighted integrals, for a nonnegative weight bounded on the finite-measure target. [WeightedQuantitative.lean](WeightedQuantitative.lean) proves an explicit bound by the absolute moment error plus twice the bound on the weight times the reference missing mass. [OverlapCoupling.lean](OverlapCoupling.lean) constructs the actual diagonal-common-part plus normalized residual-product probability coupling for two uniform restrictions of equal mass, with exact marginals and squared transport cost ≤2 times the quadratic weighted symmetric difference. [CouplingInf.lean](CouplingInf.lean) verifies the corresponding infimum of actual squared coupling costs and convergence to zero under the given moment and mass hypotheses. This is a genuine generic coupling bridge, not yet the actual whole minimizing-sequence shell convergence theorem. Four exact modules independently strict source-replayed; eight standard-axiom checkpoints.


R45 adds translation invariance of the true extended optimal squared coupling cost, and a generic bound: normalized symmetric-difference mass plus transport cost is at most twice the sum of mass and quadratic weighted symmetric-difference budgets. These are independently strict Lean; the actual uniform arbitrary-set transport-stability endpoint is not included here.

### R48: exact generic quadratic stability bridges
These three independently source-replayed Lean modules verify the generic quadratic increment from explicit limiting margins, the conditional mean-envelope algebra and pure-gap transfer, the exact unit-window symmetric-difference parameter relation, a local differentiability secant bound and subsequence-to-locality transfer. They are ingredients for the actual pure variance quantitative shell stability theorem; that full actual theorem, all-dimensional uniqueness, and the quadratic Wasserstein inequality are not established by these generic modules.
