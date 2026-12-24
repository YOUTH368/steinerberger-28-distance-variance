/- SPDX-License-Identifier: MIT -/
import ConvexVarianceHausdorffMomentCriterion
import ConvexTwoShellVarianceProfileDimThreeActual
import DimTwoActualPotentialFinalNarrow
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_finrank_two_variance_hausdorff_moment
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hcv : Convex ℝ K)
    (hvol : (volume : Measure E) K≠0) (hfin : (volume : Measure E) K≠∞) :
    let a := ∫ z : E, z ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      let H := Metric.hausdorffDist (closure K) B
      (volume : Measure E) B=(volume : Measure E) K ∧
        ((VK-VB)^2 < VB^2*((1:ℝ)/64)^(Module.finrank ℝ E+3) →
          VB^2*(H/(32*r))^(Module.finrank ℝ E+3) ≤ (VK-VB)^2) := by
  exact convex_variance_hausdorff_moment_of_criterion (by omega) (actual_finrank_two_unitBall_comparison hd) K hcv hvol hfin
#print axioms actual_finrank_two_variance_hausdorff_moment

theorem actual_finrank_three_variance_hausdorff_moment
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hcv : Convex ℝ K)
    (hvol : (volume : Measure E) K≠0) (hfin : (volume : Measure E) K≠∞) :
    let a := ∫ z : E, z ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      let H := Metric.hausdorffDist (closure K) B
      (volume : Measure E) B=(volume : Measure E) K ∧
        ((VK-VB)^2 < VB^2*((1:ℝ)/64)^(Module.finrank ℝ E+3) →
          VB^2*(H/(32*r))^(Module.finrank ℝ E+3) ≤ (VK-VB)^2) := by
  exact convex_variance_hausdorff_moment_of_criterion (by omega) (actual_finrank_three_unitBall_comparison hd) K hcv hvol hfin
#print axioms actual_finrank_three_variance_hausdorff_moment
end ConvexDistancePolar
