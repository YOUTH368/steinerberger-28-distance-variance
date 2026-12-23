/- SPDX-License-Identifier: MIT -/
import ConvexVarianceHausdorffCylinderCriterion
import ConvexVarianceHausdorffCylinderSmallGap
import ConvexTwoShellVarianceProfileDimThreeActual
import DimTwoActualPotentialFinalNarrow
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem actual_finrank_three_variance_hausdorff_cylinder
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
      let d : ℝ := Module.finrank ℝ E
      let H := Metric.hausdorffDist (closure K) B
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧ δ < 1 ∧
        VB * angularPowerProfile (1+2/d) δ ≤ VK-VB ∧
        (δ^2 < ((1:ℝ)/64)^(Module.finrank ℝ E+1) →
          VB*(4*(d+2)/d^2*(H/(32*r))^(Module.finrank ℝ E+1)) ≤ VK-VB) := by
  exact convex_variance_hausdorff_cylinder_of_unitBallMoment (by omega) (actual_finrank_three_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_three_variance_hausdorff_cylinder
theorem actual_finrank_two_variance_hausdorff_cylinder
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
      let d : ℝ := Module.finrank ℝ E
      let H := Metric.hausdorffDist (closure K) B
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧ δ < 1 ∧
        VB * angularPowerProfile (1+2/d) δ ≤ VK-VB ∧
        (δ^2 < ((1:ℝ)/64)^(Module.finrank ℝ E+1) →
          VB*(4*(d+2)/d^2*(H/(32*r))^(Module.finrank ℝ E+1)) ≤ VK-VB) := by
  exact convex_variance_hausdorff_cylinder_of_unitBallMoment (by omega) (actual_finrank_two_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_two_variance_hausdorff_cylinder
theorem actual_finrank_two_variance_hausdorff_cylinder_smallGap
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let d : ℝ := Module.finrank ℝ E
      let C := 4*(d+2)/d^2
      let H := Metric.hausdorffDist (closure K) B
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧
        (VK-VB < VB*C*((1:ℝ)/64)^(Module.finrank ℝ E+1) →
          VB*C*(H/(32*r))^(Module.finrank ℝ E+1) ≤ VK-VB) := by
  exact convex_variance_smallGap_hausdorff_cylinder_of_unitBallMoment (by omega) (actual_finrank_two_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_two_variance_hausdorff_cylinder_smallGap
theorem actual_finrank_three_variance_hausdorff_cylinder_smallGap
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let d : ℝ := Module.finrank ℝ E
      let C := 4*(d+2)/d^2
      let H := Metric.hausdorffDist (closure K) B
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧
        (VK-VB < VB*C*((1:ℝ)/64)^(Module.finrank ℝ E+1) →
          VB*C*(H/(32*r))^(Module.finrank ℝ E+1) ≤ VK-VB) := by
  exact convex_variance_smallGap_hausdorff_cylinder_of_unitBallMoment (by omega) (actual_finrank_three_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_three_variance_hausdorff_cylinder_smallGap
end ConvexDistancePolar
