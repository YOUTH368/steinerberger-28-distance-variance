<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Weak-moment bridges for fixed-volume optimizer stability

These two modules provide rigorously verified ingredients for global minimizing-sequence stability. For weakly convergent probabilities with continuous real test f, common bound on the square integrals (including the limit), and integrability of the squares, the real integral of f converges. For centered Hilbert-space probability laws under those norm-square hypotheses, the limiting law remains centered.

The second module proves that actual independent-pair mean distances converge under the same norm-square bounds and weak probability convergence. A separate exact scalar bridge gives second-moment convergence from convergence of both the cost and pair mean, when the identity cost = 2·second-moment − pair-mean² holds on the sequence and limit. A centered law whose translate is also centered necessarily has zero translation.

These are general analytic bridges, **not** a completed global shell stability or Wasserstein-2 convergence theorem for the original fixed-volume distance-variance problem. The actual application requires the compact extraction, attainment and optimizer identification, and additional comparison with the fixed minimizing shape.

Exact source-first independent replay of both modules (five printed standard-axiom endpoints). See the neutral logs. Lean 4.33.1 and pinned Mathlib; run `lake update && lake exe cache get && sh replay.sh`. Proof prose CC BY 4.0; code MIT. AI assistance was used.
