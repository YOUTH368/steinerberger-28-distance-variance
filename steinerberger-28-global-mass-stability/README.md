<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Global stability of the actual fixed-volume shell optimum

For each real Euclidean dimension d≥5 and prescribed positive finite volume v, [GlobalShellMassActual.lean](GlobalShellMassActual.lean) establishes a finite attained unrestricted minimum M of the extended pair-distance variance. It is a lower bound for every region of that volume, including infinite-second-moment competitors (whose extended variance is infinite).

For every ε>0 there exists δ>0 such that for every measurable A of volume v with variance strictly less than M+δ, there are a center q and radii 0<a<b for which the open positive-hole spherical shell S={x:a<‖x−q‖<b} has volume v, variance exactly M, and normalized symmetric-difference mass |A△S|/v<ε. This is a global stability theorem with no convexity or boundedness assumption on A. It gives an existential modulus δ(ε), modulo translation to some exact minimizing shell; it does not assert an explicit rate, uniqueness or Wasserstein convergence as a standalone theorem. The separately published dimension-specific classification supplies the canonical profile.

[GlobalShellMassStability.lean](GlobalShellMassStability.lean) proves the finite cap version using compactness of recentered capped minimizing sequences, saturation at an actual shell, and convergence of the common mass. The actual wrapper removes any auxiliary minimization hypothesis using the existing attained centered minimum and exact extended-variance identity.

Independent fresh strict replay rebuilt the exact published baseline Full.lean (from the pinned convex-gap donor and sibling source) and both new modules, with 89 printed standard-axiom checkpoints (85 baseline, four new), no author-produced olean reused. Source and baseline hashes are recorded. See neutral compilation logs. Lean 4.33.1 and pinned Mathlib: `lake update && lake exe cache get && sh replay.sh`. Proof prose CC BY 4.0; Lean source MIT. AI assistance was used.
