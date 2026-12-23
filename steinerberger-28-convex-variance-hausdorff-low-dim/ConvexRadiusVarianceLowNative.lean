/- SPDX-License-Identifier: MIT -/
import ConvexRadiusVarianceExplicit
import ConvexTwoShellVarianceProfileDimThreeActual
import DimTwoActualPotentialFinalNarrow
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_finrank_two_radius_variance_explicit
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      let d : ℝ := Module.finrank ℝ E
      (volume : Measure E) B = (volume : Measure E) K ∧
        ∀ x ∈ closure K, VB*‖x-a‖^2 ≤ 8*d^2*VK*(d/(d+2)*r^2) := by
  exact convex_radius_variance_explicit_of_criterion (by omega) (actual_finrank_two_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_two_radius_variance_explicit

theorem actual_finrank_three_radius_variance_explicit
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      let d : ℝ := Module.finrank ℝ E
      (volume : Measure E) B = (volume : Measure E) K ∧
        ∀ x ∈ closure K, VB*‖x-a‖^2 ≤ 8*d^2*VK*(d/(d+2)*r^2) := by
  exact convex_radius_variance_explicit_of_criterion (by omega) (actual_finrank_three_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_three_radius_variance_explicit

theorem actual_finrank_two_radius_variance
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      let d : ℝ := Module.finrank ℝ E
      (volume : Measure E) B = (volume : Measure E) K ∧
        ∀ x ∈ closure K, ∀ t : ℝ, 0<t → t<1 →
          VB*((1-t)^Module.finrank ℝ E * t^2 * ‖x-a‖^2) ≤ VK*(d/(d+2)*r^2) := by
  exact convex_radius_variance_of_criterion (by omega) (actual_finrank_two_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_two_radius_variance

theorem actual_finrank_three_radius_variance
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := VarianceCut.pairDistanceVariance (normalizedVolume B)
      let VK := VarianceCut.pairDistanceVariance (normalizedVolume K)
      let d : ℝ := Module.finrank ℝ E
      (volume : Measure E) B = (volume : Measure E) K ∧
        ∀ x ∈ closure K, ∀ t : ℝ, 0<t → t<1 →
          VB*((1-t)^Module.finrank ℝ E * t^2 * ‖x-a‖^2) ≤ VK*(d/(d+2)*r^2) := by
  exact convex_radius_variance_of_criterion (by omega) (actual_finrank_three_unitBall_comparison hd) K hConv hvol hfin
#print axioms actual_finrank_three_radius_variance
end ConvexDistancePolar
