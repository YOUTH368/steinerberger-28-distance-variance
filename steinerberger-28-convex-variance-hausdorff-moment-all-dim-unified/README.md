<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# All-dimensional local Hausdorff stability of convex sets

For a real finite-dimensional inner product space, d≥2, every convex set K of positive finite Haar volume admits a ball B of equal volume centered at its actual centroid. For H=HausdorffDist(closure K,B), V_K,V_B the actual uniform-pair distance variances, and r>0 the radius of B:

    (V_K−V_B)^2 < V_B^2 / 64^(d+3)
          ⇒ V_B^2 (H/(32r))^(d+3) ≤ (V_K−V_B)^2.

The theorem in ConvexVarianceHausdorffMomentAllReconstructed.lean imposes no additional analyticity, measurability, or closure hypothesis. It combines the public d=2, d=3 moment criteria with an actual d≥4 analytic comparison. The underlying variance comparison uses a concave squared-radius potential and distance negative type; the geometric estimate uses weighted moment cylinder caps.

Public base revision 337a631eed8ae7dc489991fb17bd0ebe7d9f9b0c of YOUTH368/steinerberger-28-distance-variance. The 38 unchanged prerequisite files are extracted byte-for-byte from steinerberger-28-convex-variance-hausdorff-low-dim. HighRegularizedConcavityReconstructed.lean extracts the needed high-dimensional calculus and concavity lemmas from the public high-dimension angular profile's BandBase.lean, importing the already narrowed planar kernel machinery. HighActualMomentComparisonReconstructed.lean discharges the generic UnitBallMomentVarianceComparison using the high-dimension concavity and existing generic distance negative-type comparison. The final module dispatches the three dimension cases. No BandBase import.

Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and Lean 4.33.1. The closure has 41 topologically ordered Lean files. Cold replay: prepare exact Mathlib dependency path (e.g. lake update and cache get with pinned Lake project), then run ./replay.sh or supply LEAN_DEP_PATH and LEAN_BIN explicitly.

## Exact verification
Strict author replay passed all 41 modules (38 public prerequisites freshly
compiled, then all three reconstructed sources passed).
An independent source-first reviewer then copied the exact three new sources,
used isolated copies of the 38 exact prerequisite artifacts, and freshly
compiled all three excluding author-new artifacts. All three exited 0,
and all four printed endpoints depend only on propext, Classical.choice,
Quot.sound. This is not an independently cold rebuild of all 41 modules.
The source manifest provides every exact byte hash. The final endpoint is
[ConvexVarianceHausdorffMomentAllReconstructed.lean](ConvexVarianceHausdorffMomentAllReconstructed.lean)
SHA-256 b71019768dee63f964f12b6d6be11c3e35f6738bbbfb51311b683a58c67ef9cd.
See the separate [direct sharp-exponent witness](../steinerberger-28-cap-shaving-sharpness-witness/CapShavingExponentOptimal.lean)
for the impossibility of increasing the local inverse exponent 2/(d+3).
The combination does not claim the sharp prefactor, nor a global inequality
without the stated small-deficit threshold. AI assistance was used; Lean MIT,
proof prose CC BY 4.0. No priority claim.
