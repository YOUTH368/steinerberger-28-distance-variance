/- SPDX-License-Identifier: MIT -/
import ConvexAngularVarianceFullProfile
import ConvexTwoShellVarianceProfileDimThreeActual
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem actual_finrank_three_variance_angular_profile
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧ δ < 1 ∧
        VarianceCut.pairDistanceVariance (normalizedVolume B) *
          angularPowerProfile (1+2/(Module.finrank ℝ E:ℝ)) δ ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  exact convex_variance_deficit_angularProfile_of_criterion (by omega) (actual_finrank_three_unitBall_comparison hd)
    K hConv hvol hfin
#print axioms actual_finrank_three_variance_angular_profile
end ConvexDistancePolar
